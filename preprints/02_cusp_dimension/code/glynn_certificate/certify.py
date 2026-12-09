import sys, time, pickle
from flint import acb, arb, ctx
from family_io import load_words
ctx.prec = 128
S3 = arb(3).sqrt()
C  = acb(arb(3)/2, -3*S3/2); MC = -C
CHAT = C/3
TWO3 = arb(2)/3; M13 = -arb(1)/3
OM = [acb(1), (acb(0,2*arb.pi()/3)).exp(), (acb(0,4*arb.pi()/3)).exp()]
PREF = (TWO3*MC.log()).exp()
RIN = arb(87)/25; ROUT = arb(7)/2
TWOC = 2*C
DELTA = 1e-9

def arc_pieces(center, rad, a0, a1, M):
    h = (a1-a0)/(2*M)
    rr = float((rad*h).upper())*(1+1e-10)
    out=[]
    for j in range(M):
        th = a0 + (2*j+1)*h
        pt = center + CHAT*rad*acb(0,th).exp()
        out.append(acb(pt.real+arb(0,rr), pt.imag+arb(0,rr)))
    return out

def initial_pieces(Mout, Mbite):
    tstar = 3 - (ROUT*ROUT-RIN*RIN)/12
    theta = (tstar/RIN).acos()
    alpha = ((6-tstar)/ROUT).acos()
    pi = arb.pi()
    d = arb(DELTA)
    outer = arc_pieces(acb(0), RIN, theta-d, 2*pi-theta+d, Mout)
    bite  = arc_pieces(TWOC, ROUT, pi-alpha-d, pi+alpha+d, Mbite)
    return outer+bite

def step(k, Y, lo_prod, up_prod):
    """apply psi_k to all pieces; return None if some piece is not certainly in H."""
    newY=[]; nlo=[]; nup=[]
    for y,pl,pu in zip(Y,lo_prod,up_prod):
        d = y - C
        v = d/MC
        if not (v.real > 0): return None
        lo = d.abs_lower(); hi = d.abs_upper()
        if not (lo > 0): return None
        img = OM[k]*PREF*(TWO3*v.log()).exp()
        newY.append(img)
        nlo.append(pl*TWO3*(hi**M13))
        nup.append(pu*TWO3*(lo**M13))
    return newY,nlo,nup

def contained(Y):
    # certain: |y|<=RIN and |y-2c|>=ROUT for every piece; return min margin (float) or None
    mg=1e9
    for y in Y:
        a = RIN - y.abs_upper()
        b = (y-TWOC).abs_lower() - ROUT
        if not (a >= 0 and b >= 0): return None
        mg = min(mg, float(a.lower()), float(b.lower()))
    return mg

def certify(words, Mout=2000, Mbite=600, verbose=True):
    words = [tuple(w) for w in words]
    wset = set(words)
    prefixes = set()
    for w in words:
        for i in range(len(w)+1): prefixes.add(w[:i])
    Y0 = initial_pieces(Mout, Mbite)
    one = arb(1)
    results = {}; failed = {}
    t0=time.time(); nodes=0
    stack=[((),Y0,[one]*len(Y0),[one]*len(Y0))]
    while stack:
        p,Y,lo_p,up_p = stack.pop()
        kids=[p+(k,) for k in range(3) if (p+(k,)) in prefixes]
        for q in kids:
            r = step(q[-1],Y,lo_p,up_p)
            nodes+=1
            if r is None:
                # invalid: every word with this prefix fails
                for w in words:
                    if w[:len(q)]==q: failed[w]="not in H"
                continue
            Y2,lo2,up2 = r
            if q in wset:
                mg = contained(Y2)
                blo = min(float(x.lower()) for x in lo2)
                aup = max(float(x.upper()) for x in up2)
                if mg is None: failed[q]="not contained in X"
                elif not aup<1: failed[q]=f"a_up={aup}"
                else: results[q]=(blo,aup,mg)
            if any(w[:len(q)]==q and len(w)>len(q) for w in words):
                stack.append((q,Y2,lo2,up2))
        if verbose and nodes%100==0: print(f"  nodes {nodes}, {time.time()-t0:.0f}s, certified {len(results)}",flush=True)
    return results, failed

def prefix_free_outer_first(ws):
    keys=[tuple(reversed(w)) for w in ws]
    ks=set(keys)
    for k in keys:
        for i in range(1,len(k)):
            if k[:i] in ks: return False
    return True

if __name__=="__main__":
    sel = load_words(sys.argv[1])
    Mout=int(sys.argv[2]); Mbite=int(sys.argv[3])
    print("family size",len(sel),"prefix-free (outer-first):",prefix_free_outer_first(sel))
    res,failed = certify(sel,Mout,Mbite)
    print("certified",len(res),"failed",len(failed), list(failed.items())[:3])
    good=[w for w in sel if w in res]
    print("prefix-free after dropping failures:",prefix_free_outer_first(good))
    # The stored b_lo values are nearest-rounded doubles.  The 1e-12 relative
    # safety factor dominates the double-rounding error (2^-53) and makes the
    # printed sum a rigorous lower bound for the Arb product.
    safety = arb(1) - arb(10) ** (-12)
    for t in [1.0,1.01,1.05,1.1,1.15,1.2,1.22]:
        S = sum((arb(res[w][0]) * safety)**arb(t) for w in good)
        print(f" t={t}: certified sum b_lo^t = {float(S.lower()):.5f}  > 1 : {bool(S>1)}")
    print("max a_up:",max(res[w][1] for w in good)," min margin:",min(res[w][2] for w in good))
    out = sys.argv[1].rsplit('.',1)[0] + '_cert.pkl'
    pickle.dump((good,res),open(out,"wb"))
    print("wrote",out)
