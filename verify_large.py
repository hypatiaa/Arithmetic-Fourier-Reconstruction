"""Recompute the transposed, reversed minor using exact blocked Schur complements.
All floating-point operands represent integers exactly. Do not enable fast math.
"""
from mixed import np,transfer,p,g,N,bins
from check_mixed import check
import json
from pathlib import Path
B=128
assert (B+1)*p*p < 2**53

def reduce(x):
    # Residue via quotient estimate, with correction for rounding at a boundary.
    x -= np.floor(x/p)*p
    x[x<0]+=p
    x[x>=p]-=p

def audit(filename):
    data=json.loads(Path(filename).read_text())
    assert (data['N'],data['prime'],data['root'])==(N,p,g)
    k=data['rows'][::-1]
    m=sum([bins(d) for d in data['drop']],[])[::-1]
    n=len(k)
    A=np.empty((n,n))
    for i in range(0,n,B):
        A[i:i+B]=transfer(m[i:i+B],k).T
    print('matrix ready',n,flush=True)
    det=1
    for i in range(0,n,B):
        e=min(i+B,n)
        # Eliminate on the panel. L stores the positive multipliers.
        for j in range(i,e):
            r=j+int(np.flatnonzero(A[j:,j])[0])
            if r!=j:
                A[[j,r],i:]=A[[r,j],i:]
                det=-det
            z=int(A[j,j])
            det=det*z%p
            f=A[j+1:,j]
            f*=pow(z,-1,p)
            reduce(f)
            c=A[j+1:,j+1:e]
            c-=f[:,None]*A[j,j+1:e]
            reduce(c)
        # Unit lower triangular solve, then update the trailing block.
        for j in range(i+1,e):
            A[j,e:]-=A[j,i:j]@A[i:j,e:]
            reduce(A[j,e:])
        for j in range(e,n,384):
            c=A[j:j+384,e:]
            c-=A[j:j+384,i:e]@A[i:e,e:]
            reduce(c)
    assert det==data['det_mod_p'] and det!=0
    print('PASS reversed transpose',filename,'order',n,'determinant',det,flush=True)
    check(filename)

if __name__=='__main__':audit('extended.json')
