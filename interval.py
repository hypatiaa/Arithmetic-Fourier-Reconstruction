"""Standalone exact interval decoder. No reference is passed to decode."""
import numpy as np
from pathlib import Path
import sys,hashlib
N=720720
ds=(7,8,9,10,11,12,13,15)
core=np.flatnonzero(np.gcd(np.arange(N),6)==1)
def expand(y):
 x=np.zeros(N,dtype=np.int64)
 for t,s in [(1,1),(2,-1),(3,-1),(6,1)]:
  j=core[core<=N//t]
  x[t*j%N]=s*y[:len(j)]
 return x
def folds(x):
 return [x.reshape(d,-1).sum(axis=0) for d in ds]
def decode(rhs):
 lo=np.full(len(core),-1,dtype=np.int64)
 hi=-lo
 trace=[]
 while True:
  L,H=expand(lo),expand(hi)
  L,H=np.minimum(L,H),np.maximum(L,H)
  lower,upper=folds(L),folds(H)
  a,b=lo.copy(),hi.copy()
  for d,y,m,M in zip(ds,rhs,lower,upper):
   assert y.shape==(N//d,) and y.dtype==np.int64
   assert np.all((m<=y)&(y<=M))
   for t,s in [(1,1),(2,-1),(3,-1),(6,1)]:
    j=core[core<=N//t]; r=t*j%(N//d)
    # Remove the single occurrence before bounding the other terms.
    left=y[r]-M[r]+H[t*j%N]
    right=y[r]-m[r]+L[t*j%N]
    if s==-1:left,right=-right,-left
    a[:len(j)]=np.maximum(a[:len(j)],left)
    b[:len(j)]=np.minimum(b[:len(j)],right)
  assert np.all(a<=b)
  trace.append(int(np.count_nonzero(a!=b)))
  if np.array_equal(a,lo) and np.array_equal(b,hi):break
  lo,hi=a,b
  if trace[-1]==0:break
 return lo,hi,trace
def digest(bs):return hashlib.sha256(bs).hexdigest()
if __name__=='__main__':
 P=Path(sys.argv[1])
 if sys.argv[2]=='prepare':
  # Compute exact visible fold data from the provided recording.
  raw=np.frombuffer((P/'reference.txt').read_bytes(),dtype='S1')
  x=(raw==b'+').astype(np.int64)-(raw==b'-')
  np.savez_compressed('input.npz',*folds(x))
 elif sys.argv[2]=='decode':
  with np.load('input.npz') as f:rhs=[f[k] for k in f.files]
  a,b,trace=decode(rhs)
  print('unresolved by sweep',trace)
  assert np.array_equal(a,b)
  final=expand(a)
  assert all(np.array_equal(s,t) for s,t in zip(folds(final),rhs))
  out=np.array([b'-',b'0',b'+'])[final+1].tobytes()
  Path('sweep-decoded.txt').write_bytes(out)
  print('PASS unique',len(core),'core coordinates',digest(out))
 elif sys.argv[2]=='compare':
  out=Path('sweep-decoded.txt').read_bytes()
  for name in ['reference','fresh6','refined6']:
   assert out==(P/(name+'.txt')).read_bytes()
   print('PASS',name,digest(out))
