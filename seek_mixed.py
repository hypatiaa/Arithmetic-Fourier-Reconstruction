from mixed import *
def search(q,n,limit):
    k = np.array(bins(q))
    if len(k)>n:k=np.random.default_rng(713).choice(k,n,replace=False)
    groups=[]
    piv=[]
    rows=np.zeros((len(k),len(k)),dtype=np.int64)
    for d in sorted(even,key=lambda d:len(bins(d))):
        if d%8==0:continue
        w=len(bins(d))
        if w>min(limit,len(k)-len(piv)):break
        A=transfer(bins(d),k).T.copy()
        start=len(piv)
        for i in range(start):
            if A[:,piv[i]].any():
                A=(A-A[:,piv[i],None]*rows[i])%p
        for i in range(w):
            z=np.flatnonzero(A[i])
            if not len(z):break
            j=z[0]
            t=len(piv)
            rows[t]=A[i]*pow(int(A[i,j]),-1,p)%p
            piv.append(j)
            A[i+1:] = (A[i+1:]-A[i+1:,j,None]*rows[t])%p
        if len(piv)==start+w:groups.append(d)
        else:piv=piv[:start]
    print(q,len(groups),len(piv),len(bins(q)),groups,flush=True)
    return groups,k[piv]
if __name__=='__main__':
    for q in (112,176,240,528,880,1680,2640,240240):
        search(q,480,150)
