"""High-order enclosure for the SAME infinite C19 Green differences.
Gauss exactness and a uniform Chebyshev remainder bound the integral.
See OUTWARD_TAIL.md for the complex-domain estimates and constants.
"""
import math
from functools import cache
from green_bounds import I, Q, one

def atan_recip(n):
    assert n>=5 and 5**129>Q
    s=I(0)
    for k in range(64):
        s+=((-1)**k*one)/((2*k+1)*n**(2*k+1))
    return s+I(0,1)
pi=16*atan_recip(5)-4*atan_recip(239)

def legendre(n):
    # Approximate root seeds carry no evidential weight. Certify n disjoint
    # brackets by sign changes of P_n. Use the unscaled Legendre variable.
    B=1 << (2*n+300)
    def pair(t):
        a,b=B,t
        for j in range(2,n+1):
            a,b=b,((2*j-1)*t*b-B*(j-1)*a)//(B*j)
        return a,b
    def enclose(a,b):
        return I(a*Q//B,-(-b*Q//B))
    prev=-B
    for j in range(n):
        num,den=(-math.cos(math.pi*(j+.75)/(n+.5))).as_integer_ratio()
        x=num*B//den
        for _ in range(9 if Q.bit_length()>145 else 6):
            a,b=pair(x)
            x-=b*(B*B-x*x)//(n*(a*B-x*b))
        eps=B//(Q*Q)
        assert prev<x-eps<x+eps<B
        prev=x+eps
        err=3**n
        signs=[pair(x+h)[1] for h in (-eps,eps)]
        assert min(signs)<-err and max(signs)>err
        a=pair(x)[0]
        rad=err+n*n*eps  # Markov inequality on [-1,1]
        p=enclose(a-rad,a+rad)
        t=enclose(x-eps,x+eps)
        yield (one+t)/2,(one-t**2)/(n*p)**2

def cosines(t,D):
    # Taylor remainder below one raw unit throughout [0,pi].
    assert 0<=t.lo<=t.hi<4*Q and 4**96*Q<math.factorial(96)
    z=t**2
    v=one
    for i in range(47,0,-1):
        v=one-v*z/(2*i*(2*i-1))
    c=v+I(-1,1)
    row=[one,c]
    for _ in range(2,D+1):
        k=len(row)
        row.append(2*row[k//2]*row[(k+1)//2]-row[k%2])
    return row

def table(N=192,D=26,K=18):
    if not __debug__: raise RuntimeError("Enable assertions")
    assert N>=2 and 1<=K<=D and 5**129>Q
    quad=list(legendre(N))
    total=sum(w for _,w in quad)
    assert total.lo<=Q<=total.hi
    # Tensor product has factors w_i*w_j*3/(2π)*r^k/sqrt(A B),
    # cos(a t), cos(b t v). Bound error from three lower endpoints.
    rounding=0
    def down(xs):
        assert all(-2*Q<=x.lo<=x.hi<=2*Q for x in xs)
        return [x.lo for x in xs]
    outer=[]
    inner=[]
    for u,outer_weight in quad:
        t=pi*u
        ct=cosines(t,D)
        b=ct[1]
        outer.append(down(ct))
        trig=[]
        powers=[]
        for v,weight in quad:
            cv=cosines(t*v,D)
            c=cv[1]
            B=7-b*c
            disc=((5-2*b-2*c-b*c)*B).sqrt()
            r=(1+b+c)/(6-b-c-b*c+disc)
            f=outer_weight*weight*3*t/(2*pi*disc)
            p=[f]
            for _ in range(K):
                p.append(p[-1]*r)
            trig.append(down(cv))
            powers.append(down(p))
            # Telescope each product. Both cosine factors are at most two
            # in modulus, including their rounded endpoints.
            dx=max(x.hi-x.lo for x in ct)+max(x.hi-x.lo for x in cv)
            rounding+=4*max(x.hi-x.lo for x in p)
            rounding+=-(-(2*max(abs(x.lo) for x in p)*dx)//Q)
        tr=list(zip(*trig))
        inner.append([[sum(x*y for x,y in zip(p,col)) for col in tr]
                      for p in zip(*powers)])
    # One triangle at a time. Gauss integrates degree 2N-1. Analytic
    # error <= 32 M (2/3)^(2N) per triangle, including both variables.
    def triangle(k,a,b):
        return sum(outer[i][a]*inner[i][k][b] for i in range(N))
    vals={}
    for k in range(K+1):
        for a in range(k,D+1):
            for b in range(a,D+1):
                s=triangle(k,a,b)+triangle(k,b,a)
                M=2*6**k*2**(a+b)
                e=2*rounding+1+64*M*Q*2**(2*N)//3**(2*N)
                vals[k,a,b]=I(s//Q**2-e,-(-s//Q**2)+e)
    return vals

def difference(vals):
    def G(*xyz):
        return vals[tuple(sorted(map(abs,xyz)))]
    @cache
    def odd(p):
        x,y,z=p
        if y==z: return I(0)
        return (G(x,y+1,z-1)-G(x,z+1,y-1))/2
    return odd
