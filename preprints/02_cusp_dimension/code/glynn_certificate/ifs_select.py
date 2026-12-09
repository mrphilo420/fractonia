import numpy as np, sys, time, pickle
from ifs_explore import *
def explore2(Rin,Rout,N,P=1200):
    B=make_boundary(Rin,Rout,P)
    tol=0.0
    good=[]
    stack=[((),B,np.zeros(len(B)))]
    while stack:
        word,Y,L=stack.pop()
        if len(word)>=N: continue
        if not inH(Y,margin=1e-6): continue
        dY=np.log(dpsi(Y))
        for k in range(3):
            Z=psi(k,Y); LL=L+dY
            w2=word+(k,)
            m1=Rin-np.abs(Z).max(); m2=(np.abs(Z-2*c)-Rout).min()
            if m1>=0 and m2>=0:
                good.append((w2,LL.min(),LL.max(),min(m1,m2)))
            if len(w2)<N: stack.append((w2,Z,LL))
    return good
def select(good,s,amax=0.999):
    trie={}
    for w,lb,la,mg in good:
        if la<np.log(amax): trie[tuple(reversed(w))]=np.exp(s*lb)
    kids={}
    for key in trie:
        for i in range(len(key)): kids.setdefault(key[:i],set()).add(key[:i+1])
    memo={}
    def best(p):
        if p in memo: return memo[p]
        own=trie.get(p,0.0); ch=[best(k) for k in kids.get(p,())]
        cs=sum(v[0] for v in ch)
        if own>=cs and own>0: memo[p]=(own,[p])
        else: memo[p]=(cs,[x for v in ch for x in v[1]])
        return memo[p]
    tot=0;sel=[]
    for k in kids.get((),()):
        v=best(k); tot+=v[0]; sel+=v[1]
    return tot,[tuple(reversed(k)) for k in sel]   # back to application order
if __name__=="__main__":
    Rin=float(sys.argv[1]); Rout=float(sys.argv[2]); N=int(sys.argv[3])
    t=time.time(); good=explore2(Rin,Rout,N)
    print("good words",len(good),f"({time.time()-t:.0f}s)")
    print("min margin among good words:",min(g[3] for g in good),"  max sup|psi'| among good:",float(np.exp(max(g[2] for g in good))))
    for s in [1.0,1.1,1.2,1.3]:
        tot,sel=select(good,s)
        mm=min(g[3] for g in good if g[0] in set(sel))
        print(f"s={s}: best sum {tot:.4f} with {len(sel)} words, max length {max(len(w) for w in sel)}, min margin in selection {mm:.4f}")
        if s==1.1: pickle.dump(sel,open(f"sel_{N}.pkl","wb"))
