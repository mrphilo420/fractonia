import pickle, numpy as np, sys
from flint import arb, ctx
from ifs_explore import c, w3, pref, psi
from family_io import load_certified, load_words
Rin,Rout=3.48,3.50
try:
    good,res=load_certified("certified_family.json")
except FileNotFoundError:
    good,res=pickle.load(open("sel10_s120_k1_cert.pkl","rb"))
# best certified exponent
ctx.prec=128
for t in [1.2,1.22,1.24,1.26,1.28,1.3]:
    S=sum(arb(res[w][0])**arb(t) for w in good)
    print(f"t={t}: certified sum = {float(S.lower()):.5f}  >1: {bool(S>1)}")
rng=np.random.default_rng(3)
def sample_X(n):
    out=[]
    while len(out)<n:
        z=complex(rng.uniform(-Rin,Rin),rng.uniform(-Rin,Rin))
        if abs(z)<=Rin and abs(z-2*c)>=Rout: out.append(z)
    return np.array(out)
def forward(w,P):
    for k in w: P=psi(k,P)
    return P
def in_image(w,Y):
    """is y in psi_w(X)?  invert outermost letter first."""
    Y=Y.copy(); alive=np.ones(len(Y),bool)
    for k in reversed(w):             # outermost = last applied
        u=Y/((w3**k)*pref)
        alive&=(np.abs(np.angle(u))<np.pi/3)
        Y=c+(-c)*np.power(u,1.5)       # principal 3/2 power, arg(u) in (-pi/3,pi/3)
    alive&=(np.abs(Y)<=Rin)&(np.abs(Y-2*c)>=Rout)
    return alive
def run(words_all, words_test, npts):
    viol=0; tests=0
    for w in words_test:
        Y=forward(w,sample_X(npts))
        for w2 in words_all:
            if w2==w: continue
            hit=in_image(w2,Y); tests+=len(Y)
            viol+=int(hit.sum())
    return viol,tests
try:
    sel6=load_words("sel6.pkl")
    v,t=run(sel6,sel6,60); print(f"171-word family: image-in-other-image violations {v} / {t} point-tests")
except FileNotFoundError:
    sel6=None
    print("sel6.pkl not shipped; skipping the 171-word family check.")
sub=good[::36]
v,t=run(good,sub,30); print(f"3566-word family (subsample of {len(sub)} words vs all): violations {v} / {t} point-tests")
# sanity of the test itself: a word's own image should be recognised
if sel6 is not None:
    w=sel6[5]; Y=forward(w,sample_X(200)); print("self-recognition rate:",in_image(w,Y).mean())
