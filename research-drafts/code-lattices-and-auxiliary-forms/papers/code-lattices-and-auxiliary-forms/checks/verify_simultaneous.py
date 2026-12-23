"""Exact interval proof for simultaneous rounding. Run with Python 3, assertions enabled."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from functools import lru_cache

@lru_cache(None)
def loglow(x):
    z=(x-1)/(x+1)
    return 2*sum(z**i/i for i in range(1,40,2))
@lru_cache(None)
def f(x):
    return x*loglow(1/x)
@lru_cache(None)
def e(x,k):
    return (k*x-round(k*x))**2/x

def certify(B):
    G=Q(2*B-1,2*B-2)
    goal=Q(1) if B==121 else G*(1-Q(1,B-1))
    count=0
    def test(I):
        nonlocal count
        count+=1
        cost=sum(min(f(l),f(r)) for l,r in I)
        if cost>goal:return
        tail=Q(1,10)
        while tail>Q(1,100) and f(tail*Q(9,10))>goal-cost:
            tail*=Q(9,10)
        lo=sum(l for l,r in I)+cost/G-(goal-cost)*Q(6,5)
        hi=sum(r for l,r in I)+goal/G+(goal-cost)/loglow(1/tail)
        if B!=121 and lo>hi//1:return
        for k in [1,2,3,4,6]:
            upper=sum(max(e(l,k),e(r,k)) for l,r in I)
            upper+=(goal-cost)*k*k*max(Q(1,4),1/loglow(1/tail))
            amax = goal/G if B < 25 else Q(1)
            if upper<1-(1+k*k*amax)/B:return
        assert I and count<30000
        i=max(range(len(I)),key=lambda i:I[i][1]-I[i][0])
        l,r=I[i];m=(l+r)/2
        assert r-l>Q(1,10**10),I
        for J in [(l,m),(m,r)]:
            A=I.copy();A[i]=J
            if all(a[0]<=b[1] for a,b in zip(A,A[1:])):test(A)
    cuts=[Q(1,10),Q(1,8),Q(1,6),Q(1,4),Q(3,8),Q(5,12),Q(1,2),Q(7,12),Q(5,8),Q(3,4),Q(5,6)]
    assert 7*min(f(cuts[0]),f(cuts[-1]))>goal
    for n in range(7):
        for I in combinations_with_replacement(list(zip(cuts,cuts[1:])),n):
            test(list(I))
    print(B,count)

def certify3(high):
    G=Q(1061,1000)
    R=Q(7 if high else 6,8)
    goal=G*R
    count=0
    def test(I):
        nonlocal count
        count+=1
        cost=sum(min(f(l),f(r))*(1 if l<Q(1,4) else Q(106,100) if high else Q(991,1000)) for l,r in I)
        if cost>goal:return
        tail=Q(1,20)
        rem=goal-cost
        lo=sum(l for l,r in I)+cost/G-rem*Q(6,5)
        hi=sum(r for l,r in I)+Q(7,8)+rem/loglow(1/tail)
        if lo>hi//1:return
        amax=min(Q(7,8),hi//1-sum(l for l,r in I)+rem*Q(6,5))
        for j in range(5):
            if amax < cost/G:return
            rem=min(goal,G*amax)-cost
            LL=loglow(1/tail)
            for k in [1,2]:
                need=(1-(k*k*amax+1)/9-sum(max(e(l,k),e(r,k)) for l,r in I))/(k*k)
                if need > rem/LL:return
                vmax=(rem-LL*need)/(Q(82,100)-LL/5)
                amax=min(amax,hi//1-sum(l for l,r in I)-need+Q(6,5)*vmax)
        assert I and count<300000
        i=max(range(len(I)),key=lambda i:I[i][1]-I[i][0])
        l,r=I[i];m=(l+r)/2
        assert r-l>Q(1,10**7),I
        for J in [(l,m),(m,r)]:
            A=I.copy();A[i]=J
            if all(a[0]<=b[1] for a,b in zip(A,A[1:])):test(A)
    cuts=[Q(1,20),Q(1,10),Q(1,4),Q(1,2),Q(3,4),Q(5,6)]
    assert 7*Q(991,1000)*min(f(cuts[0]),f(cuts[-1]))>goal
    for n in range(7):
        for I in combinations_with_replacement(list(zip(cuts,cuts[1:])),n):test(list(I))
    print(high,count)

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    certify3(False)
    certify3(True)
    for B in range(16,122):
        certify(B)
