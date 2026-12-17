"""Independent masked-prediction check. Use only the two visible folds, no hidden bins."""
import math, json
import numpy as np

def expand(n,core,x):
    out=np.zeros(n,dtype=x.dtype)
    for m,s in [(1,1),(2,-1),(3,-1),(6,1)]:
        use=core<=n//m
        out[m*core[use]%n]=s*x[use]
    return out

def decode(p,q):
    # p = pair sums, q = triple sums. Zero-based arrays store sample N at 0.
    h=len(p)//6
    if h<=0 or h%6 or len(p)!=6*h or len(q)!=4*h:raise ValueError('invalid fold lengths')
    j=np.arange(1,h+1)
    j=j[np.gcd(j,6)==1]
    D=[-p[(2*(j+i*h))%(6*h)] for i in range(3)]
    T=[-p[(3*(j+i*h))%(6*h)] for i in range(2)]
    y0=q[j]-D[1]+T[1]-D[0]-p[j+2*h]+T[0]
    y1=T[1]-D[0]+y0
    y2=T[0]-y0
    y=[y0,y1,y2,D[0]-y0,D[1]-y1,D[2]-y2]
    y.extend([p[(j+i*h)%(6*h)]-y[i] for i in range(6)])
    return expand(12*h,np.concatenate([j+i*h for i in range(12)]),np.concatenate(y))

def test(x):
    n=len(x)
    exact=decode(x.reshape(2,-1).sum(0),x.reshape(3,-1).sum(0))
    # Independent second run takes only visible DFT bins.
    f=np.fft.fft(x)
    hidden=np.gcd(np.arange(n),6)==1
    v=f.copy()
    v[hidden]=0
    guess=decode(np.fft.ifft(v[::2]),np.fft.ifft(v[::3]))
    y=np.rint(guess.real).astype(np.int64)
    counts=dict(n=n,masked=int(hidden.sum()),sectors=len(set(n//np.gcd(np.flatnonzero(hidden),n))),
                exact_fold_errors=int((exact!=x).sum()),max_fft_sample_error=float(np.abs(guess-x).max()),
                rounded_sample_errors=int((x!=y).sum()),hidden_bin_mismatches=int((np.fft.fft(y)[hidden]!=f[hidden]).sum()))
    assert np.array_equal(x,exact) and np.array_equal(x,y)
    return counts

if __name__=='__main__':
    n=720720
    x=np.ones(n+1,dtype=np.int64)
    for p in range(2,n+1):
        if x[p]==1:
            x[p::p]*=-p
            x[p*p::p*p]=0
    mu=np.roll(np.sign(x[1:]),1)
    core=np.arange(1,n+1)
    core=core[np.gcd(core,6)==1]
    rng=np.random.default_rng(n)
    ctrl=expand(n,core,rng.integers(-7,8,size=len(core)))
    print(json.dumps(dict(mobius=test(mu),independent_integer_core=test(ctrl)),indent=2))
