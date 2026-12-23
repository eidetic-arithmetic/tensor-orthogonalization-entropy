"""Exhaust the possible norm multisets for a strictly better primitive optimum."""
from collections import Counter
from functools import cache
from math import isqrt, prod
from itertools import product

BOUND = 2**13 * 3**5


@cache
def val(n, p=3):
    return 0 if n % p else 1 + val(n//p, p)


def descend(t):
    # One index-three hyperplane. Each block records rank and nonsquare bit.
    for j,(r,s) in enumerate(t):
        if r == 0:
            continue
        for sign in (0,1):
            if r == 1 and sign != s:
                continue
            u = list(t)
            u[j] = (r-1,s^sign)
            m,h = u[j+2]
            u[j+2] = (m+1,h^sign)
            yield tuple(u)
        if r >= 3 or (r == 2 and s == 1):
            u = list(t)
            u[j] = (r-2,s^1)
            m,h = u[j+1]
            u[j+1] = (m+2,h^1)
            yield tuple(u)


def lists_for(t,e):
    # n = 3^j m. Enumerate even m units in increasing order within a block.
    layers = [j for j in reversed(range(len(t))) for _ in range(t[j][0])]
    floors = [(16,8,4,2)[min(j,3)] for j in layers]
    suffix = [prod(floors[i:]) for i in range(17)]
    stop = (BOUND**2-1)//9**e
    if suffix[0] > stop:
        return
    def visit(i,prev,bit,Q,norms):
        if i == 16:
            y = isqrt(Q)
            if y*y == Q:
                yield y*3**e, tuple(sorted(norms))
            return
        j = layers[i]
        end = 16 - sum(r for r,_ in t[:j])
        m = max(floors[i],prev)
        while Q*m**(end-i)*suffix[end] <= stop:
            if m%3 and not (j == 0 and m == 22):
                s = bit ^ (m%3 == 2)
                last = i+1 == end
                if not last or s == t[j][1]:
                    yield from visit(i+1,0 if last else m,0 if last else s,
                                     Q*m,norms+(m*3**j,))
            m += 2
    yield from visit(0,0,0,1,())


def valid(n):
    return (n == 16 or n >= 24) and n%6 in (0,4)


def layer(P,p):
    a = max(val(x,p) for x in P)
    return a, [x for x in P if val(x,p)==a]


@cache
def pair_possible(p,x,y):
    # A dependence mod p gives every nonzero multiple of the same relation.
    for a in range(1,p):
        for b in range(1,p//2+1):
            c = min(a*b%p, -a*b%p)
            n,r = divmod(x*b*b+y*c*c,p*p)
            if r or not valid(n):
                break
        else:
            return True
    return False


def local(P):
    c = Counter(P)
    if c[36]>10:
        return "omega36"
    b,T = layer(P,3)
    if b>4 and len(T)==1:
        return "top3"
    if b==4 and len(T)==2 and (T[0]==T[1] or sum(T)%243==0):
        return "pair3"
    if T == [162]*3:
        return "triple3"
    a,T = layer(P,2)
    if len(T)<7 and max(Counter(T).values())*2>len(T):
        return "binary"
    if len(T)<7 and len(set(T))==2 and not pair_possible(2,*sorted(set(T))):
        return "binary-pairs"
    if len(T)==2 and a>=2:
        B = [n for n in P if val(n,2)==a-1]
        x,y = T
        bit = ((x+y)//2**(a+1))%2
        if not bit:
            if not B and ((x+y)%16 or not valid((x+y)//16)):
                return "mod4"
            if len(B)==1 or (len(B)==2 and B[0]==B[1]):
                return "next2"
        else:
            if not B:
                return "next2"
            if len(B) in (1,3) and len(set(B))==1 and not pair_possible(2,x,B[0]):
                return "next2"
    for p in (5,7,11,13,17,19,23,29,31,37,41,43,47):
        a,T = layer(P,p)
        if a and (len(T)==1 or (len(T)==2 and not pair_possible(p,*T))):
            return "odd"
    return None


def generate():
    types = {tuple((n,0) for n in (1,4,6,4,1)+(0,)*12)}
    for e in range(7):
        counts = Counter()
        left = []
        for t in types:
            for d,P in lists_for(t,e):
                r = local(P)
                counts[r or "next"] += 1
                if not r:
                    left.append((d,P))
        print(e,len(types),sum(counts.values()),sorted(counts.items()),flush=True)
        yield e, sorted(left)
        if e<6:
            types = {s for t in types for s in descend(t)}


@cache
def dual_ok(e,terms):
    # Given weights w, assign classes t in each abelian group of order 3^e.
    # Any relation with cost < 24 must have cost 16 unless it is trivial.
    shapes = [[()],[(3,)],[(9,),(3,3)],[(27,),(9,3),(3,3,3)]]
    scale = 3**max(0,max(b for b,m in terms)-4)
    items = sorted((81*scale*m//3**b,b) for b,m in terms if 81*m < 24*3**b)
    if not items:
        return True
    for shape in shapes[e]:
        group = list(product(*(range(d) for d in shape)))
        def add(u,v,k):
            return tuple((a+k*b)%d for a,b,d in zip(u,v,shape))
        zero = group[0]
        def search(i,lo,states):
            w,b = items[i]
            limit = isqrt((24*scale-1)//w)
            for j in range(lo,len(group)):
                v = group[j]
                if v > add(zero,v,-1) or add(zero,v,3**(b-1)) != zero:
                    continue
                bad = False
                for k in range(1,limit+1):
                    for x in states.get(add(zero,v,k),()):
                        q = x+k*k*w
                        if q < 24*scale and q != 16*scale:
                            bad = True
                            break
                    if bad:
                        break
                if bad:
                    continue
                if i+1 == len(items):
                    return True
                more = {}
                for u,costs in states.items():
                    for x in costs:
                        K = isqrt((24*scale-1-x)//w)
                        for k in range(-K,K+1):
                            more.setdefault(add(u,v,k),set()).add(x+w*k*k)
                if search(i+1,j if items[i+1]==items[i] else 0,more):
                    return True
            return False
        if search(0,0,{zero:{0}}):
            return True
    return False


def dual_filter(e,P):
    terms = tuple(sorted((val(n),n//3**val(n)) for n in P if n%27 == 0))
    if e<=3 and all(n%3 == 0 for n in P):
        if e==0:
            return "rank"
        if sum(81*m < 8*3**b for b,m in terms) > (3**(e-1)-1)//2:
            return "quotient"
    if e<=3 and not dual_ok(e,terms):
        return "dual"
    return None


def finite_lemma(P):
    a,T = layer(P,2)
    c = Counter(P)
    ones = [n for n in P if val(n)==1]
    if c[16]:
        if c[36] > 8:
            return "A"
        if ones and c[36] > 5:
            return "B"
        if ones==[24,24] and c[54] > 8:
            return "C"
    if c[24]:
        if c[36] > 7:
            return "D"
        if c[36] >= 7 and c[54] >= 6:
            return "E"
    if a==2:
        if c[36] >= 10 and len(T)<12:
            return "F"
        if c[36] >= 7 and len(T)<10 and c[54] >= 7:
            return "G"
    raise ValueError(f"open pattern {P}")


if __name__ == "__main__":
    total,final = 0,0
    for e,entries in generate():
        count = Counter()
        total += len(entries)
        for d,P in entries:
            r = dual_filter(e,P)
            if r:
                count[r] += 1
                continue
            lemma = finite_lemma(P)
            final += 1
            count["finite"] += 1
            print("row",e,d,lemma,*P)
        print("after local tests", e, sorted(count.items()))
    print("PASS arithmetic",total,"local survivors,",final,"finite cases")
