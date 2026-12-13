"""All-degree crossed-polynomial certificate and independent sparse coefficient tests."""
from fractions import Fraction as Q
from math import factorial, prod
from itertools import combinations
from functools import lru_cache
from collections import defaultdict

a=Q(231,100)
def u(s):
    return 4*(s+1)*(s+2)/(a+2*s)/(a+2*s+1)
def add(*ps):
    return tuple(sum(c[i] for c in ps if i<len(c)) for i in range(max(map(len,ps))))
def mul(*ps):
    z=(1,)
    for p in ps:
        t=[0]*(len(z)+len(p)-1)
        for i,v in enumerate(z):
            for j,w in enumerate(p):
                t[i+j]+=v*w
        z=tuple(t)
    return z
def sub(p,q):
    return add(p,tuple(-x for x in q))
def pos(p):
    return p[0]>0 and all(x>=0 for x in p)
def all_degree():
    assert 1<a<4 and a*a-a-3>0 and 5*a*a-3*a-20<0
    # The coefficient check for i with alpha_i=2*t+eps and t≥0.
    for eps in [0,1]:
        assert mul((1+eps,2),(2+eps,2))==mul((2,),(1+2*eps,2),(1,1))
    # All parities E are covered. Coefficients in s ascending.
    for E in range(5):
        h,b=divmod(E,2)
        assert sub(mul((1,1),(2+b,1)),mul((1-h,1),(2+b+h,1)))==(h*(h+1+b),0,0)
    assert sub(mul((2,1),(a+2,2)),mul((3,1),(a,2)))==(4-a,0,0)
    assert 4-a>0
    # F(s)=u(0) denominator-crossed against u(s); s=2+t.
    x=a*(a+1)
    F=sub(mul((8,),(a+4,2),(a+5,2)),mul((4*x,),(3,1),(4,1)))
    assert F==mul((4,),(2,1),(20+3*a-5*a*a,8-x)) and pos(F)
    assert u(1)>u(0)>u(2)
    assert [u(i) for i in range(3)]==[Q(80000,76461),Q(80000,76287),Q(480000,461261)]
    c0=u(0)*(1+u(1)); c1=u(1)*(1+u(2)); row=u(1)*(1+u(0))
    assert c0==Q(12502960000,5832980307) and c1==Q(75300880000,35188217907)
    assert row==Q(12516880000,5832980307) and row>c0>c1
    print("all degrees: checked both coordinate parities, five E, odd comparison and u0-tail coefficients",F)
    print("squared row, column, second candidate:",row,c0,c1)
    print("squared row-minus-column",row-c0,"ratio",row/c0)
    scale=Q(28,41)
    assert scale**2*c0==Q(1400331520000,1400748556581)<1
    assert scale**2*row==Q(1401890560000,1400748556581)>1
    print("scaled column < 1 < row (squares):",scale**2*c0,scale**2*row)
    return row,c0

@lru_cache(None)
def weight(alpha):
    return prod(factorial(i) for i in alpha)/prod(a+i for i in range(sum(alpha))) if sum(alpha) else Q(1)
def basis(n,d):
    if d==1:
        yield (n,)
    else:
        for m in range(n+1):
            yield from ((m,)+b for b in basis(n-m,d-1))
def shift(alpha,i,inc=2):
    return alpha[:i]+(alpha[i]+inc,)+alpha[i+1:]
def T(f):
    g=defaultdict(Q)
    for alpha,v in f.items():
        for i in range(4):
            g[shift(alpha,i)]+=v
    return dict(g)
def D(f):
    g=defaultdict(Q)
    for alpha,v in f.items():
        for i,m in enumerate(alpha[:4]):
            if m>=2:
                g[shift(alpha,i,-2)]+=v*m*(m-1)
    return dict(g)
def norm(f):
    return sum(weight(k)*abs(v)**2 for k,v in f.items())
def plus(f,g):
    return {i:f.get(i,0)+g.get(i,0) for i in set(f)|set(g)}
def scalar(q,f):
    return {i:q*v for i,v in f.items()}
def exact_replay():
    # Build multiplications directly from coefficients, not the u formula.
    r,c=all_degree()
    for d in [4,5,7]:
        one={(0,)*d:Q(1)}
        p=T(one); p2=T(p)
        assert norm(p)+norm(p2)==c
        x,y=p,scalar(norm(p),one)
        assert norm(plus(T(x),T(T(y))))==r*(norm(x)+norm(y))
        assert norm(plus(T(x),T(T(y))))>c*(norm(x)+norm(y))
        f=one
        for s in range(10):
            g=T(f)
            assert norm(g)==u(s)*norm(f)
            f=g
    # Independent per-monomial replay of the commutator, and weighted
    # Cauchy estimate after regrouping, including extra coordinates.
    tests=0
    for d,limit in [(4,12),(5,7),(7,5)]:
        for n in range(limit+1):
            for alpha in basis(n,d):
                m=sum(alpha[:4])
                f={alpha:Q(1)}
                assert D(T(f))==plus(T(D(f)),scalar(4*m+8,f))
                val=sum(Q(sum(t//2 for t in beta[:4]),beta[i]//2)*weight(beta)
                     for i in range(4) for beta in [shift(alpha,i)])
                assert val<=u(m//2)*weight(alpha)
                tests+=1
    print("Fischer commutator and coefficient replay:",tests,"basis inputs; row/column witnesses d=4,5,7; PASS")
if __name__=="__main__":
    exact_replay()
