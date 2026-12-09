import numpy as np, sys, time
from scipy.optimize import brentq
s3=np.sqrt(3); c=1.5-1j*1.5*s3; ac=abs(c); chat=c/ac
R=brentq(lambda r:r**1.5-r-ac,1,10)
w3=np.exp(2j*np.pi/3); mc=-c; pref=np.exp((2/3)*np.log(mc))
def psi(k,w):
    v=(w-c)/mc
    return (w3**k)*pref*np.exp((2/3)*np.log(v))
def dpsi(w): return (2/3)*np.abs(w-c)**(-1/3)
def inH(w,margin=1e-9): return np.all(((w*np.conj(chat)).real) < ac-margin)

def make_boundary(Rin,Rout,P=1200):
    th=np.linspace(0,2*np.pi,200000,endpoint=False)
    outer=Rin*np.exp(1j*th); outer=outer[np.abs(outer-2*c)>=Rout]
    bite=2*c+Rout*np.exp(1j*th); bite=bite[np.abs(bite)<=Rin]
    # subsample evenly by arclength index
    outer=outer[np.linspace(0,len(outer)-1,P//2).astype(int)]
    bite=bite[np.linspace(0,len(bite)-1,P//2).astype(int)]
    return np.concatenate([outer,bite])

def explore(Rin,Rout,N,P=1200,verbose=True):
    B=make_boundary(Rin,Rout,P)
    tol=1e-12
    def inX(y): return np.all(np.abs(y)<=Rin+tol) and np.all(np.abs(y-2*c)>=Rout-tol)
    good=[]   # (application tuple, log b)
    stack=[((),B,np.zeros(len(B)))]
    nodes=0
    while stack:
        word,Y,L=stack.pop()
        if len(word)>=N: continue
        for k in range(3):
            if not inH(Y): continue
            Z=psi(k,Y); LL=L+np.log(dpsi(Y)); nodes+=1
            w2=word+(k,)
            if inX(Z):
                good.append((w2,LL.min()))
            if len(w2)<N: stack.append((w2,Z,LL))
    return good,nodes

def best_sum(good,s):
    # prefix-free (outer-first reading) selection maximizing sum b^s via DP on trie
    trie={}
    for w,lb in good:
        key=tuple(reversed(w))
        trie[key]=np.exp(s*lb)
    # children map
    kids={}
    for key in trie:
        for i in range(len(key)):
            kids.setdefault(key[:i],set()).add(key[:i+1])
    memo={}
    def best(pref_):
        if pref_ in memo: return memo[pref_]
        own=trie.get(pref_,0.0)
        ch=sum(best(k) for k in kids.get(pref_,()))
        memo[pref_]=max(own,ch); return memo[pref_]
    sys.setrecursionlimit(10000)
    tot=sum(best(k) for k in kids.get((),()))
    return tot

if __name__=="__main__":
    Rin=float(sys.argv[1]); Rout=float(sys.argv[2]); N=int(sys.argv[3])
    t=time.time()
    good,nodes=explore(Rin,Rout,N)
    print(f"R={R:.5f} Rin={Rin} Rout={Rout} N={N}: nodes={nodes} good words={len(good)} ({time.time()-t:.0f}s)")
    from collections import Counter
    print("good words by length:",sorted(Counter(len(w) for w,_ in good).items()))
    for s in [1.0,1.05,1.1,1.2]:
        print(f" s={s}: max prefix-free sum b^s = {best_sum(good,s):.4f}")
    top=sorted(good,key=lambda g:-g[1])[:8]
    print(" largest b:",[("".join(map(str,w)),round(float(np.exp(lb)),4)) for w,lb in top])
