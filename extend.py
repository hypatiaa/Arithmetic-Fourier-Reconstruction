"""Blocked elimination. Float64 represents every dot product here exactly."""
from mixed import *
import json
from pathlib import Path
assert 256*p*p+p < 2**53
def run(n=8200):
    q=240240
    k=np.random.default_rng(713).choice(bins(q),n,replace=False)
    A=np.empty((n,n))
    t,det,drop=0,1,[]
    for d in sorted(even,key=lambda d:len(bins(d))):
        if d%8==0 or d%36==0:continue
        if t+len(bins(d))>n:break
        old=t,det
        for l in range(0,len(bins(d)),192):
            m=bins(d)[l:l+192]
            B=transfer(m,k).astype(float)
            for i in range(0,t,192):
                e=min(i+192,t)
                for j in range(i,e):
                    B[j+1:e]-=A[j+1:e,j,None]*B[j]
                    B[j+1:e]%=p
                B[e:]=(B[e:]-A[e:,i:e]@B[i:e])%p
            for j in range(len(m)):
                z=np.flatnonzero(B[t:,j])
                if not len(z):break
                a=t+z[0]
                B[[a,t]]=B[[t,a]]
                A[[a,t],:t]=A[[t,a],:t]
                k[[a,t]]=k[[t,a]]
                pivot=int(B[t,j])
                det=det*pivot%p
                A[t+1:,t]=B[t+1:,j]*pow(pivot,-1,p)%p
                B[t+1:,j+1:]=(B[t+1:,j+1:]-A[t+1:,t,None]*B[t,j+1:])%p
                t+=1
            else:continue
            t,det=old
            print("skip",d,flush=True)
            break
        else:
            drop.append(d)
            print(len(drop),d,t,det,flush=True)
            Path('extended.json').write_text(json.dumps(dict(N=N,prime=p,root=g,add=q,drop=drop,
                hidden_sectors=143+len(drop),hidden_bins=440440+t-len(bins(q)),order=t,det_mod_p=det,
                rows=list(map(int,k[:t]))),indent=2))
if __name__=='__main__':run()
