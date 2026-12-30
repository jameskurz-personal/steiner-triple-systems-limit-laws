import sys,glob,numpy as np
L=dict(P=(24,1,2),M=(12,1,1),C=(12,2,0)); rows={}
for f in glob.glob(sys.argv[1]+'/mc_*.txt'):
    a=np.loadtxt(f,ndmin=2)
    if a.size and len(a)>50: rows[int(a[0,0])]=a[:,1:]
def est(q,n):
    N=q[0]; m=q[1:4]/N; c0=[n*n/24,n*n/12,n*n/12]
    V=q[4:7]/N-m**2; cv=[q[7]/N-m[0]*m[1],q[8]/N-m[0]*m[2],q[9]/N-m[1]*m[2]]
    A=[24,12,12]
    return np.array([m[i]*A[i]/n for i in range(3)]+[(A[i]*V[i]-n*n)/n for i in range(3)]+[x/n for x in cv])
names=['meanP','meanM','meanC6','varP','varM','varC6','covPM','covPC6','covMC6']; pred=[1,1,2,3,2,2,-.25,0,0]
ns=sorted(rows); E={};S={}
for n in ns:
    a=rows[n]; tot=a.sum(0); e=est(tot,n); J=np.array([est(tot-r,n) for r in a]); g=len(a)
    E[n]=e; S[n]=np.sqrt((g-1)/g*((J-J.mean(0))**2).sum(0))
    print(n,'samples',int(tot[0]),' '.join(f'{x:.3f}±{s:.3f}' for x,s in zip(e,S[n])))
print('raw means at each n (P):',{n:round((E[n][0]*n+n*n)/24-0,4) if 0 else round(E[n][0]*n/24+n*n/24,4) for n in ns})
for lo,deg in((27,1),(27,2),(21,2)):
    u=[n for n in ns if n>=lo]
    if len(u)<=deg+0: continue
    X=np.array([[n**-float(p) for p in range(deg+1)] for n in u]); out=[]
    for i in range(9):
        w=1/np.array([S[n][i] for n in u]); C=np.linalg.inv((X*w[:,None]).T@(X*w[:,None])); b=C@((X*w[:,None]).T@(w*np.array([E[n][i] for n in u])))
        chi=(((X@b-np.array([E[n][i] for n in u]))*w)**2).sum(); out.append(f'{names[i]}: {b[0]:.3f}±{C[0,0]**.5:.3f} (pred {pred[i]}, chi2 {chi:.1f})')
    print('fit n>=',lo,'deg',deg,'dof',len(u)-deg-1,'\n  '+'\n  '.join(out))
