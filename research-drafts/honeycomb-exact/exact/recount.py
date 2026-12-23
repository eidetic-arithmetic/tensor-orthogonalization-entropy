"""Second pass over the local types and short dual relations. Python >=3.10."""
import runpy
from pathlib import Path
from itertools import product
from functools import cache
from math import isqrt, prod

src = runpy.run_path(str(Path(__file__).with_name("index.py")))
start = tuple((n,0) for n in (1,4,6,4,1)+(0,)*12)


@cache
def backward(t, steps):
    if steps==0:
        return t==start
    for j,(n,s) in enumerate(t):
        if n==0:
            continue
        for size,shift,sign in ((1,2,0),(1,2,1),(2,1,1)):
            if j<shift or n<size or (n==size and s!=sign):
                continue
            u = list(t)
            u[j] = (n-size,s^sign)
            a,b = u[j-shift]
            u[j-shift] = (a+size,b^sign)
            if backward(tuple(u),steps-1):
                return True
    return False


@cache
def blocks(j,n,s,cap):
    # Choose the half-units in descending order, checking the block determinant
    # in F_3 by multiplication. A cap applies to their entire product.
    low = [8,4,2,1][min(j,3)]
    out = []
    def walk(r,upper,p,values):
        if not r:
            if (p*2**n)%3==1+s:
                out.append((p,values))
            return
        for u in range(low,min(upper,cap//(p*low**(r-1)))+1):
            if u%3 and (j or 2*u!=22):
                walk(r-1,u,p*u,values+(2*u*3**j,))
    walk(n,cap,1,())
    return out


def recombine(t,e):
    cap = ((7776**2)-1)//9**e
    data = [(j,n,s,[8,4,2,1][min(j,3)]**n) for j,(n,s) in enumerate(t) if n]
    minimum = prod(z[3] for z in data)
    if minimum>cap:
        return
    factors = [blocks(j,n,s,cap*f//minimum) for j,n,s,f in data]
    for L in factors:
        if not L:
            return
        L.sort()
    factors.sort(key=len)
    floor = [prod(L[0][0] for L in factors[i+1:]) for i in range(len(factors))]
    def visit(i,a,p):
        if i==len(factors):
            if isqrt(a)**2 == a:
                yield (256*3**e*isqrt(a),tuple(sorted(p)))
            return
        for b,v in factors[i]:
            if a*b*floor[i]>cap:
                break
            yield from visit(i+1,a*b,p+v)
    yield from visit(0,1,())


# For a failed dual assignment, check infeasibility using explicit short
# coefficient lists. No dynamic program for reachable costs is used here.
@cache
def challenge(e,terms):
    den = 3**max(0,max(b for b,m in terms)-4)
    W = sorted((m*81*den//3**b,3**(b-1)) for b,m in terms if 81*m<24*3**b)
    bad = [[] for _ in W]
    def build(i,q,coeff):
        if coeff and coeff[-1]>0 and q!=16*den:
            bad[i-1].append(coeff)
        if i<len(W):
            w = W[i][0]
            r = isqrt((24*den-1-q)//w)
            for a in range(-r,r+1):
                build(i+1,q+a*a*w,coeff+(a,))
    build(0,0,())
    for shape in ((1,),(3,),(9,),(3,3),(27,),(9,3),(3,3,3)):
        if prod(shape)!=3**e:
            continue
        D = list(product(*(range(k) for k in shape)))
        def extend(vals):
            i = len(vals)
            if i==len(W):
                return True
            for v in D:
                if any(x*W[i][1]%k for x,k in zip(v,shape)):
                    continue
                if v<tuple(-x%k for x,k in zip(v,shape)):
                    continue
                if i and W[i]==W[i-1] and v>vals[-1]:
                    continue
                new = vals+(v,)
                def relation(co):
                    return all(sum(x*y for x,y in zip(co,col))%k==0
                               for col,k in zip(zip(*new),shape))
                if any(relation(co) for co in bad[i]):
                    continue
                if extend(new):
                    return True
            return False
        if extend(()):
            raise ValueError(("surviving dual assignment",terms,shape))
    return True


def run():
    types = {start}
    for e in range(7):
        cnt = denied = 0
        for t in sorted(types):
            if not backward(t,e):
                raise ValueError("nonreversible transition")
            X = sorted(recombine(t,e))
            if X != sorted(src["lists_for"](t,e)):
                raise ValueError(("pattern mismatch",e,t))
            cnt += len(X)
            for d,P in X:
                if src["local"](P) or src["dual_filter"](e,P)!="dual":
                    continue
                terms = tuple(sorted((src["val"](n),n//3**src["val"](n))
                                     for n in P if n%27==0))
                challenge(e,terms)
                denied += 1
        print("recount",e,cnt,"explicit dual exclusions",denied,flush=True)
        if e<6:
            types = {u for t in types for u in src["descend"](t)}
    print("PASS recount")


if __name__=="__main__":
    run()
