"""Recompute an exact nonzero minor over a prime field. No floating-point rank tests."""
import json
from mixed import N, M, p, g, bins, even, odd, transfer, np

def certify(q,drop,limit,filename):
    assert q in odd and set(drop)<=set(even) and len(set(drop))==len(drop)
    m = sum((bins(d) for d in drop),[])
    k = np.random.default_rng(713).choice(bins(q),limit,replace=False)
    assert len(m)<=len(k)
    # Build columns in batches. A dot product in transfer contains at most
    # twelve products whose factors are bounded by p and 5p.
    assert 100*p*p < 2**63
    A = np.empty((len(k),len(m)),dtype=np.int64)
    for i in range(0,len(m),80):
        A[:,i:i+80] = transfer(m[i:i+80],k)
    # Keep original row order except for the pivot selection below.
    det = 1
    for i in range(len(m)):
        candidates = np.flatnonzero(A[i:,i])
        if not len(candidates):
            print('dependent at',i,'of',len(m),flush=True)
            return
        t = i+candidates[0]
        A[[i,t]] = A[[t,i]]
        k[[i,t]] = k[[t,i]]
        val = int(A[i,i])
        det = det*val%p
        A[i,i:] = A[i,i:]*pow(val,-1,p)%p
        for j in range(i+1,len(k),64):
            B = A[j:j+64,i:]
            B[:] = (B - B[:,0,None]*A[i,i:])%p
    assert det
    data = dict(N=N,prime=p,root=g,add=q,drop=drop,hidden_sectors=144+len(drop)-1,
                hidden_bins=440440+len(m)-len(bins(q)),order=len(m),det_mod_p=det,
                rows=list(map(int,k[:len(m)])))
    print({a:b for a,b in data.items() if a!='rows'},flush=True)
    if filename:
        with open(filename,'w') as f:
            json.dump(data,f,indent=2)

if __name__ == '__main__':
    certify(6864,[6,12,18,30,42,60,66,78,84,90,126,132,156,210,198,234,330,390,420,462,630],
            1140,'minor.json')
    certify(18480,[6,12,18,30,42,60,66,78,84,90,126,132,156,210,198,234,330,390,420,462,630,660,546,780,924],
            1810,'larger.json')
