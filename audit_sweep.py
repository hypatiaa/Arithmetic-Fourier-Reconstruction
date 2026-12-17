from pathlib import Path
import numpy as np, sys, re

P=Path(sys.argv[1])
N=720720
D=(7,8,9,10,11,12,13,15)
def read(file):
 a=np.frombuffer(file.read_bytes(),dtype='S1')
 assert len(a)==N and np.isin(a,[b'+',b'-',b'0']).all()
 return (a==b'+').astype(int)-(a==b'-')
def check(x):
 j=np.arange(1,N+1)
 for p in [2,3]:
  k=j[:N//p]
  assert (x[p*k%N]==np.where(k%p,-x[k],0)).all()
 return True
x=read(P/'reference.txt')
mu=np.ones(N+1,dtype=int)
prime=np.ones(N+1,bool)
for p in range(2,N+1):
 if prime[p]:
  prime[2*p::p]=False
  mu[p::p]*=-1
  mu[p*p::p*p]=0
mu[0]=mu[-1]
assert np.array_equal(mu[:-1],x) and check(x)
s=(P/'Sixth.lean').read_text(encoding='utf8')
i=np.arange(N)
z=np.ones(N,int)
for c,m in zip('huvw',[720,7,11,13]):
 a=int(re.search('def '+c+r'.*?digit (0x[0-9a-fA-F]+)',s)[1],16)
 z*=np.array([((a>>(2*j))&3)-1 for j in range(m)])[i%m]
assert check(z)
g=np.gcd(i,N)
assert np.array_equal(g>6,np.logical_or.reduce([i%d==0 for d in D]))
for d in D:assert not z.reshape(d,-1).sum(0).any()
assert z.reshape(6,-1).sum(0)[5]==-6
print('sieve and witness match. support',np.count_nonzero(z),'violations -/+ ',[(abs(x+b*z)>1).sum().item() for b in [-1,1]])
print('masked',sum(g<=6),'common hidden sectors',[N//j for j in range(1,7) if (N//j)%144==0])
print('witness FFT active gcds diagnostic',np.unique(g[np.abs(np.fft.fft(z))>1e-6]))
from scipy.sparse import csr_matrix,vstack
core=i[np.gcd(i,6)==1]
def build(d):
 rows=[];cols=[];vals=[]
 for a in [1,2,3,6]:
  j=core[core<=N//a]
  rows.extend(a*j%(N//d));cols.extend(range(len(j)));vals.extend([1 if a in (1,6) else -1]*len(j))
 return csr_matrix((vals,(rows,cols)),shape=(N//d,len(core)))
A=vstack([build(d) for d in D]).tocsr()
assert not (A@z[core]).any()
# Independent sparse signed matrix propagation
l=-np.ones(len(core),dtype=np.int64)
u=-l
y=A@x[core]
assert np.array_equal(y,np.concatenate([x.reshape(d,-1).sum(0) for d in D]))
assert (abs(A.data)==1).all()
C=A.tocoo()
steps=[]
for it in range(9):
 m=(A@(l+u)-abs(A)@(u-l))//2
 M=(A@(l+u)+abs(A)@(u-l))//2
 i,j,s=C.row,C.col,C.data
 low=np.where(s==1,y[i]-M[i]+u[j],m[i]-y[i]+u[j])
 high=np.where(s==1,y[i]-m[i]+l[j],M[i]-y[i]+l[j])
 np.maximum.at(l,j,low)
 np.minimum.at(u,j,high)
 assert (l<=u).all()
 steps.append(int(sum(l!=u)))
print('independent signed matrix sweeps',steps)
assert np.array_equal(l,u) and np.array_equal(l,x[core])
print('PASS sparse bounds and sieve agree')
