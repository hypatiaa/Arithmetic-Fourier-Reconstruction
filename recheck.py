"""Verify the stored square determinants with transposed, reversed matrices."""
from check_mixed import check
from mixed import transfer,p,g,bins,N,np
import json
from pathlib import Path

for filename in ('minor.json','larger.json'):
    check(filename)
    data=json.loads(Path(filename).read_text())
    assert (data['N'],data['prime'],data['root'])==(N,p,g)
    k=data['rows'][::-1]
    m=sum([bins(d) for d in data['drop']],[])[::-1]
    # Both reversals together preserve determinant, as does transpose.
    A=np.vstack([transfer(m[i:i+64],k).T for i in range(0,len(k),64)])
    det=1
    for j in range(len(k)):
        if A[j,j]==0:
            r=j+int(np.flatnonzero(A[j:,j])[0])
            A[[j,r]]=A[[r,j]]
            det=-det
        pivot=int(A[j,j])
        det=det*pivot%p
        factor=A[j+1:,j]*pow(pivot,-1,p)%p
        for r in range(j+1,len(k),48):
            sl=slice(r,r+48)
            A[sl,j+1:]=(A[sl,j+1:]-factor[r-j-1:r-j-1+48,None]*A[j,j+1:])%p
    assert det==data['det_mod_p'] and det!=0
    print('PASS transposed reversed determinant',filename,det,flush=True)
