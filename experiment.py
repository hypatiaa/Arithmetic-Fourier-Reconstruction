"""Standalone reproduction. Run python experiment.py with NumPy."""
import json
import numpy as np
from decoder import expand, test, decode

def mobius(n):
    x = np.ones(n+1, dtype=np.int64)
    for p in range(2, n+1):
        if x[p] == 1:
            x[p::p] *= -p
            x[p*p::p*p] = 0
    return np.roll(np.sign(x[1:]), 1)

def passes(visible, hidden, groups, valid, structured):
    signs = np.array([[1], [-1], [-1], [1]])
    z = np.fft.ifft(visible).real
    for _ in range(5):
        if structured:
            core = (signs*z[groups]*valid).sum(axis=0)/valid.sum(axis=0)
            guess = np.zeros_like(z)
            guess[groups[valid]] = (signs*np.clip(np.rint(core), -1, 1))[valid]
        else:
            guess = np.clip(np.rint(z), -1, 1)
        yield guess
        f = np.fft.fft(guess)
        f[~hidden] = visible[~hidden]
        z = np.fft.ifft(f).real

def run():
    n = 720720
    k = np.arange(n)
    hidden = np.gcd(k,n)==1
    j = k[np.gcd(k,6)==1]
    indices = np.array([j,2*j,3*j,6*j])
    ok = indices <= n
    x = mobius(n)
    rng = np.random.default_rng(n)
    a = x[j].copy()
    for size in range(1,5):
        group = ok.sum(axis=0)==size
        a[group] = rng.permutation(a[group])
    shuffled = expand(n,j,a)
    assert np.array_equal(np.sort(shuffled),np.sort(x))
    out = dict(numpy=np.__version__, top_count=int(hidden.sum()))
    for label, signal, prior in [('mobius',x,True), ('core_shuffle',shuffled,True),
                                  ('round_only',x,False), ('random_round',rng.permutation(x),False)]:
        truth = np.fft.fft(signal)
        vis = truth.copy()
        vis[hidden] = 0
        errors = []
        for guess in passes(vis,hidden,indices%n,ok,prior):
            errors.append(int(np.count_nonzero(guess!=signal)))
        residual = (np.fft.fft(guess)-truth)[hidden]
        skill = 1-np.sum(abs(residual)**2)/np.sum(abs(truth[hidden])**2)
        out[label] = dict(errors=errors, final_skill=float(skill))
    assert out['mobius']['errors']==[44942,10058,965,7,0]
    assert out['core_shuffle']['errors'][-1]==0
    out['wide_mobius'] = test(x)
    out['wide_independent'] = test(expand(n,j,np.random.default_rng(n).integers(-7,8,size=len(j))))
    for key in ('wide_mobius','wide_independent'):
        assert out[key]['hidden_bin_mismatches']==0
    # Test every core basis vector for the smallest admissible size.
    for j0 in range(1,73):
        if np.gcd(j0,6)==1:
            u = expand(72,np.array([j0]),np.array([1]))
            assert np.array_equal(decode(u.reshape(2,-1).sum(0),u.reshape(3,-1).sum(0)),u)
    out['basis_checks_N72'] = 24
    return out

if __name__=='__main__':
    print(json.dumps(run(),indent=2))
