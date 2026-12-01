import numpy as np, sys, time
from scipy.optimize import linprog
M=int(sys.argv[1]); kappa=float(sys.argv[2]); cap=int(sys.argv[3])
S=2*M-1
wins=[(k,w) for w in range(1,S+1) for k in range(0,S-w+1)]
Wm=np.zeros((len(wins),S)); fac=np.zeros(len(wins))
for r,(k,w) in enumerate(wins): Wm[r,k:k+w]=1; fac[r]=M/(w+1)
# pair-index matrix: P[s,i,j]=1 if i+j==s
def lin_form(l):
    # L_w(a)= fac*sum_{(i,j) in w} (l_i a_j + l_j a_i - l_i l_j) = coef.a - const
    C=np.zeros((S,M)); K=np.zeros(S)
    for i in range(M):
        for j in range(M):
            s=i+j; C[s,j]+=l[i]; C[s,i]+=l[j]; K[s]+=l[i]*l[j]
    return fac[:,None]*(Wm@C), fac*(Wm@K)
nodes=0; leaves=0; maxd=0; vol=0.0; tlast=time.time()
def tighten(l,u):
    for _ in range(2):
        sl,su=l.sum(),u.sum()
        if sl>1+1e-12 or su<1-1e-12: return False
        l2=np.maximum(l,1-(su-u)); u2=np.minimum(u,1-(sl-l)); l,u=l2,u2
        if (l>u+1e-12).any(): return False
    return l,u
def cert(l,u):
    G,K=lin_form(l)
    n=M+1
    c=np.zeros(n); c[-1]=1   # min t
    A=np.hstack([-G,np.ones((len(wins),1))]); b=-K   # t - G a >= -K  -> -(t - G a) <= K ... 
    # constraint: t >= G a - K  -> G a - t <= K
    A=np.hstack([G,-np.ones((len(wins),1))]); b=K
    r=linprog(c,A_ub=A,b_ub=b,A_eq=[list(np.ones(M))+[0]],b_eq=[1],bounds=[(l[i],u[i]) for i in range(M)]+[(None,None)],method='highs')
    return r.fun
stack=[(np.zeros(M),np.ones(M),0)]; t0=time.time()
while stack and nodes<cap:
    l,u,d=stack.pop(); nodes+=1
    t=tighten(l,u)
    if t is False:
        vol+=2.0**(-d); continue
    l,u=t
    if cert(l,u)>=kappa-1e-12:
        leaves+=1; vol+=2.0**(-d); continue
    maxd=max(maxd,d)
    if time.time()-tlast>120:
        tlast=time.time(); print(f'  progress: nodes={nodes} leaves={leaves} certified_root_box_fraction={vol:.6f} maxdepth={maxd} t={time.time()-t0:.0f}s',flush=True)
    i=int(np.argmax(u-l)); mid=(l[i]+u[i])/2
    u1=u.copy(); u1[i]=mid; l2=l.copy(); l2[i]=mid
    stack.append((l,u1,d+1)); stack.append((l2,u,d+1))
print(f"certified_root_box_fraction={vol:.6f}"); print(f"M={M} kappa={kappa} c<={np.sqrt(2/kappa):.4f}: LP-McCormick B&B nodes={nodes} leaves={leaves} open={len(stack)} maxdepth={maxd} time={time.time()-t0:.0f}s {'(CAP)' if stack else 'DONE'}")
