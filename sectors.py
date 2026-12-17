"""Complete-sector deletion audit. NumPy uses sample zero for x(N)."""
import json
from math import gcd
import numpy as np
from experiment import mobius
from decoder import expand

N = 720720
M = N // 2
h = N // 12
bins = np.arange(N)
orders = N // np.gcd(N, bins)
keep = (bins%2==0) & (bins%16!=0) & (bins%18!=0)
sectors = np.unique(orders[keep])
hidden = np.unique(orders[~keep])
assert not set(hidden) & set(sectors)
assert len(sectors)==96 and len(hidden)==144
assert np.all(~keep[bins[np.gcd(bins,6)==1]])
assert keep.sum()==280280

def inverse(values):
    # Only retained bins, followed by zero fill in the even grid.
    grid = np.zeros(M,complex)
    grid[bins[keep]//2] = values
    partial = np.fft.ifft(grid)
    i = np.arange(M)
    a = (i + 45045*((-i)%4))%M
    b = (i + 40040*(i%9))%M
    c = (a+b-i)%M
    assert not (a%4).any() and not (b%9).any() and not (c%36).any()
    P = partial[i] - partial[a] - partial[b] + partial[c]
    j = np.arange(1,h+1)
    j = j[np.gcd(j,6)==1]
    D = [-P[2*(j+r*h)] for r in range(3)]
    T = [-P[3*(j+r*h)] for r in range(2)]
    y0 = (P[6*j]-T[1]+D[0])/2
    v = [y0,T[1]-D[0]+y0,T[0]-y0]
    v.extend(D[r]-v[r] for r in range(3))
    v.extend(P[j+r*h]-v[r] for r in range(6))
    return expand(N,np.concatenate([j+r*h for r in range(12)]),np.concatenate(v))

def audit(x):
    y = inverse(np.fft.fft(x)[keep])
    error = float(np.max(abs(x-y)))
    assert error<1e-9
    return error

def main():
    rng = np.random.default_rng(N)
    j = bins[np.gcd(bins,6)==1]
    x = expand(N,j,rng.normal(size=len(j))+1j*rng.normal(size=len(j)))
    checks = {}
    for q in sectors:
        k = M//int(q)
        lines = (k + np.arange(6)*(M//6))%M
        seen = 2*lines[keep[2*lines]]
        assert len(seen) and set(orders[seen])=={q}
        checks[str(q)] = seen.tolist()
    tail = ((bins>M)&(bins%6==1)).astype(float)
    observed = bins[keep & (abs(np.fft.fft(tail))>1e-7)]
    assert set(orders[observed])=={6}
    print(json.dumps(dict(hidden_sectors=len(hidden),retained_sectors=len(sectors),
        hidden_bins=int((~keep).sum()),retained_bins=int(keep.sum()),
        mobius_error=audit(mobius(N)),complex_error=audit(x),
        ternary_witness_bins=observed.tolist(),critical_visible_bins=checks),indent=2))

if __name__ == '__main__':
    main()
