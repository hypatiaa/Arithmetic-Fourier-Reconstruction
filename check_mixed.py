"""Independent full-length transform checks of the selected minor and its indexing."""
import json
import sys
from math import gcd
from pathlib import Path
from mixed import N,M,h,p,g,W,np,transfer,bins,even,odd
from decoder import expand

def ntt(a,sign):
    # DIT transform along the final axis, exact int64. No dot product exceeds
    # 13*(p-1)^2 < 2^48. Intermediate values are reduced between layers.
    n=a.shape[-1]
    if n==1:
        return a
    r=next(d for d in (2,3,5,7,11,13) if n%d==0)
    z=ntt(a.reshape(*a.shape[:-1],n//r,r).swapaxes(-1,-2),sign)
    z=z*W[(sign*(N//n)*np.arange(r)[:,None]*np.arange(n//r))%N]%p
    u=W[(sign*(N//r)*np.arange(r)[:,None]*np.arange(r))%N]
    return ((u@z)%p).reshape(a.shape)

def check(filename):
    info=json.loads(Path(filename).read_text())
    drop=info['drop']
    q=info['add']
    assert q in odd and len(set(drop))==len(drop) and set(drop)<=set(even)
    retain=(set(even)-set(drop))|{q}
    idx=np.arange(N)
    order=N//np.gcd(idx,N)
    mask=~np.isin(order,list(retain))
    assert mask.sum()==info['hidden_bins']
    assert len(np.unique(order[mask]))==info['hidden_sectors']
    assert mask[np.gcd(idx,6)==1].all()
    rows=np.array(info['rows'])
    cols=np.array(sum((bins(d) for d in drop),[]))
    assert len(set(rows))==len(rows)==len(cols)==info['order']
    assert (order[rows]==q).all()
    rng=np.random.default_rng(829)
    weights=rng.integers(1,p,len(cols))
    prediction=np.zeros(len(rows),dtype=np.int64)
    for i in range(0,len(cols),96):
        prediction+=transfer(cols[i:i+96],rows)@weights[i:i+96]
    prediction%=p
    R=np.zeros(M,dtype=np.int64)
    R[cols//2]=weights
    z=ntt(R,1)
    assert np.array_equal(ntt(z,-1),R*M%p)
    t=np.arange(M)
    a=(t + 45045*((-t)%4))%M
    b=(t + 40040*(t%9))%M
    P=(z-z[a]-z[b]+z[(a+b-t)%M])%p
    j=np.arange(1,h+1)
    j=j[np.gcd(j,6)==1]
    D=[-P[2*(j+r*h)] for r in range(3)]
    T=[-P[3*(j+r*h)] for r in range(2)]
    v=[(P[6*j]-T[1]+D[0])*((p+1)//2)%p]
    v.extend([T[1]-D[0]+v[0],T[0]-v[0]])
    v.extend(D[r]-v[r] for r in range(3))
    v.extend(P[j+r*h]-v[r] for r in range(6))
    x=expand(N,np.concatenate([j+r*h for r in range(12)]),np.concatenate(v))%p
    assert np.array_equal((x[:M]+x[M:])%p,P)
    X=ntt(x,-1)
    assert np.array_equal(X[cols],M*weights%p)
    assert not X[np.isin(order,list(retain-{q}))].any()
    assert np.array_equal(X[rows],prediction)
    print('PASS',filename,'retained sectors',len(retain),'retained bins',int((~mask).sum()),
          'full NTT rows matched',len(rows),'root',g)

if __name__=='__main__':
    for f in sys.argv[1:] or ['minor.json','larger.json']:
        check(f)
