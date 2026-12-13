"""Exact low dimensional *supplement* to the all-degree textbook proof."""
from itertools import product
from math import prod,factorial
from fractions import Fraction as Q
from functools import cache
from collections import Counter,defaultdict
a=Q(231,100)
@cache
def levels(s):
    return tuple(v for v in product(range(s+1),repeat=4) if sum(v)==s)
@cache
def shifts(k):
    return Counter(tuple(2*w.count(i) for i in range(4)) for w in product(range(4),repeat=k))
@cache
def b(z,h):
    return Q(prod(factorial(i)for i in z)*factorial(h),prod(a+i for i in range(sum(z)+h)))
def basis(e,t):return [tuple(y+2*k for y,k in zip(e,q)) for q in levels(t)]
def norm(ps,h=0):return sum(v*v*b(k,h) for k,v in ps.items())
U=[norm(shifts(k+1))/norm(shifts(k)) for k in range(4)]
C,R=U[0]+U[0]*U[1],U[1]+U[0]*U[1]
assert C>U[1]+U[1]*U[2] and R>C
assert R/C==Q(156461,156287)
assert norm(shifts(2))*(1+norm(shifts(1)))**2==R*(norm(shifts(1))+norm(shifts(1))**2)
print('U,C,R,R/C',U,C,R,R/C)
def certify(e,s,h,row):
    inp=[(z,1) for z in basis(e,s)]
    if row:inp.extend((z,2) for z in basis(e,s-1))
    n=len(inp)
    G=[[Q()]*n for _ in inp]
    for i,(z,k)in enumerate(inp):G[i][i]=(R if row else C)*b(z,h)
    by=defaultdict(list)
    for i,(z,k) in enumerate(inp):
        for p in ([k] if row else [1,2]):
            for t,v in shifts(p).items():
                y=tuple(x+w for x,w in zip(z,t))
                by[y].append((i,v))
    for y,L in by.items():
        v=b(y,h)
        for i,c in L:
            for j,d in L:
                G[i][j]-=c*d*v
    null=0
    for i in range(n):
        t=G[i][i]
        assert t>=0
        if not t:
            assert not any(G[i][i:])
            null+=1
            continue
        for j in range(i+1,n):
            ratio=G[i][j]/t
            if not ratio:continue
            for k in range(j,n):
                G[j][k]-=ratio*G[i][k]
    return null
num=0;roots=[]
for e,s,h,r in product(product(range(2),repeat=4), range(4), [0,1,8], [False,True]):
    v=certify(e,s,h,r)
    if v:roots.append((sum(e),s,h,r,v))
    num+=1
assert roots==[(0,0,0,False,1),(0,1,0,True,1)]
print('Gram PSD',num,'of which singular',roots)
