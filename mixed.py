"""Exact modular minor search for mixed conductor selections."""
import numpy as np
from math import gcd, isqrt
from functools import lru_cache

N = 720720
M, h = N//2, N//12
p, g = 4324321, 2515964
assert all(p % n for n in range(2,isqrt(p)+1))
assert pow(g,N,p)==1 and all(pow(g,N//q,p)!=1 for q in (2,3,5,7,11,13))
W = np.empty(N,dtype=np.int64)
v = 1
for i in range(N):
    W[i] = v
    v = v*g % p
# S[r] = sum of g^(r*j) over cores 1<=j<=h.
r = np.arange(N,dtype=np.int64)
den = (1-W[6*r%N])%p
inv = np.ones(N,dtype=np.int64)
for bit in bin(p-2)[2:]:
    inv = inv*inv%p
    if bit=='1':
        inv = inv*den%p
S = (1-W[r%12*h])*inv%p
S[den==0] = h//6
S = S*(W+W[5*r%N])%p
T = (1,2,3,6)
even = [6*d for d in range(1,h+1) if h%d==0]
odd = [q for q in range(16,N+1,16) if N%q==0 and q%9]
@lru_cache(None)
def bins(q):
    return [N//q*i for i in range(1,q) if gcd(i,q)==1]

def transfer(m,k):
    # Full even bin m and full odd bin k. Use P without the common factor 1/M.
    m,k = np.array(m,dtype=np.int64),np.array(k,dtype=np.int64)
    # Replacing (-n mod 4) by -n in the 45045 shift changes the
    # exponent by a multiple of N only for these input columns.
    if np.any(m % 4): raise ValueError("requires full input frequencies divisible by four")
    B = np.zeros((len(k),len(m)),dtype=np.int64)
    for scale,sign in [(1,1),(1-45045,-1),(1+40040,-1),(1-45045+40040,1)]:
        L = (m*scale)%N
        # coefficients of g^(s L j) for s = 1,2,3,6
        def P(s,i):
            a = np.zeros((4,len(m)),dtype=np.int64)
            a[T.index(s)] = W[(L*s*i)%12*h]
            return a
        D = [-P(2,i) for i in range(3)]
        U = [-P(3,i) for i in range(2)]
        y = [(P(6,0)-U[1]+D[0])*((p+1)//2)%p]
        y.extend([U[1]-D[0]+y[0],U[0]-y[0]])
        y.extend(D[i]-y[i] for i in range(3))
        y.extend(P(1,i)-y[i] for i in range(6))
        for t,sg in zip(T,(1,-1,-1,1)):
            A = W[(-k[:,None]*t*np.arange(12//t))%12*h]
            for u,s in enumerate(T):
                C = (A @ np.array(y[:12//t])[:,u,:])%p
                B += sign*sg*C*S[(s*L[None,:]-t*k[:,None])%N]
    return B%p

def rank(A):
    A = A.copy()
    i = 0
    for j in range(A.shape[1]):
        piv = np.flatnonzero(A[i:,j])
        if len(piv)==0:continue
        z = i+piv[0]
        A[[z,i]] = A[[i,z]]
        A[i,j:] = A[i,j:]*pow(int(A[i,j]),-1,p)%p
        A[i+1:,j:] = (A[i+1:,j:] - A[i+1:,j,None]*A[i,j:])%p
        i+=1
    return i

if __name__=='__main__':
    for q in (48,240,336,528,624,240240):
        k = bins(q)[:110]
        m = []
        good = []
        for d in sorted(even,key=lambda d:len(bins(d)))[:20]:
            if d%8==0: continue
            if len(m)+len(bins(d))>len(k): continue
            A=transfer(m+bins(d),k)
            if rank(A)==A.shape[1]:
                m+=bins(d)
                good.append(d)
        print(q,good,len(m),flush=True)
