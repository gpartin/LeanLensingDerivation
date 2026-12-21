"""Enclose the odd part of the infinite C19 Green kernel.
Integer fixed point, exact trigonometric polynomial quadrature and a uniform remainder.
No field evolution, finite box boundary condition or sampling of the singular integrand.
"""
from functools import cache
from itertools import combinations_with_replacement
from math import isqrt
import sys

Q = 1 << 112

class I:
    __slots__ = ("lo","hi")
    def __init__(self, lo, hi=None):
        self.lo, self.hi = lo, lo if hi is None else hi
        assert self.lo <= self.hi
    def __neg__(self):
        return I(-self.hi,-self.lo)
    def __add__(self, y):
        if type(y) is int: return I(self.lo+y*Q,self.hi+y*Q)
        return I(self.lo+y.lo,self.hi+y.hi)
    __radd__ = __add__
    def __sub__(self,y): return self+(-y)
    def __rsub__(self,y): return -self+y
    def __mul__(self,y):
        if type(y) is int:
            return I(self.lo*y,self.hi*y) if y>=0 else I(self.hi*y,self.lo*y)
        a,b = self.lo,self.hi
        c,d = y.lo,y.hi
        vals = a*c,a*d,b*c,b*d
        return I(min(vals)//Q,-(-max(vals)//Q))
    __rmul__ = __mul__
    def __truediv__(self,y):
        if type(y) is int:
            assert y>0
            return I(self.lo//y,-(-self.hi//y))
        assert y.lo>0
        return self * I(Q*Q//y.hi,-(-Q*Q//y.lo))
    def __pow__(self,n):
        assert type(n) is int and n>=0
        if n==0: return one
        if n==1: return self
        a = self**(n//2)
        s = I(0 if a.lo<=0<=a.hi else min(a.lo*a.lo,a.hi*a.hi)//Q,
              -(-max(a.lo*a.lo,a.hi*a.hi)//Q))
        return s if n%2==0 else self*s
    def sqrt(self):
        assert self.lo>=0
        return I(isqrt(self.lo*Q),isqrt(self.hi*Q)+1)
    def __str__(self):
        def fmt(x):
            return ('-' if x<0 else '')+str(abs(x)//10**12)+'.'+str(abs(x)%10**12).zfill(12)
        return '['+fmt(self.lo*10**12//Q)+', '+fmt(-(-self.hi*10**12//Q))+']'
    __repr__=__str__

one = I(Q)
def green(m=32, radius=20):
    """Produce the kernel's mirror-odd derivative input for j=(0,1,-1).
    The offset p is measured from j. All polynomial integrals below are
    normalized torus means. The shifted M-point rule has no zero node.
    """
    if not __debug__: raise RuntimeError("Assertions must be enabled")
    M = 4*m
    assert m>=4 and m&(m-1)==0 and radius+3*m-4<M
    @cache
    def cos(k):
        k %= 2*M
        if k>M: return cos(2*M-k)
        if 2*k>M: return -cos(M-k)
        if k==0: return one
        if 2*k==M: return I(0)
        return ((one+cos(2*k))/2).sqrt()
    n=M//2
    c=[cos(2*i+1) for i in range(n)]
    freq=[[cos(t*(2*i+1)) for i in range(n)] for t in range(radius+1)]
    # Use downward-rounded fixed-point nodes for the separable transform.
    # E is a uniform error allowance in raw units for each tensor product.
    width=max(v.hi-v.lo for row in freq for v in row)
    assert all(-Q<=v.lo<=v.hi<=Q for row in freq for v in row)
    tab={}
    E=0
    residual=I(0)
    weighted=I(0)
    for i,j,k in combinations_with_replacement(range(n),3):
        a,b,c0=c[i],c[j],c[k]
        x=(6-a-b-c0-a*b-a*c0-b*c0)/8
        assert x.lo>0 and x.hi<=Q
        r=one
        y=x
        for level in range(m.bit_length()-1):
            if level==m.bit_length()-2: r=r**2  # include r_(m/2)
            r=r*(1-y)**2
            y=4*y*(1-y)
            y=I(max(0,y.lo),min(Q,y.hi))
        P=(1-r)/x
        tab[i,j,k]=P.lo
        E=max(E,P.hi-P.lo + 3*width*((max(abs(P.lo),abs(P.hi))+Q-1)//Q))
        multiplicity=1 if i==k else 3 if i==j or j==k else 6
        residual+=r*multiplicity
        weighted+=r*(3-a-b-c0)*multiplicity
    mean=residual/n**3
    moment=weighted/n**3
    # Symmetry in coordinates, then three exact integer contractions.
    f=[[v.lo for v in row] for row in freq]
    @cache
    def along(t,i,j):
        return sum(w*tab[tuple(sorted((i,j,k)))] for k,w in enumerate(f[t]))
    @cache
    def twice(t,u,i):
        return sum(w*along(t,*sorted((i,j))) for j,w in enumerate(f[u]))
    @cache
    def approx(indices):
        t,u,v=indices
        a=sum(w*twice(t,u,i) for i,w in enumerate(f[v]))
        den=n**3*Q**3
        return I(a//den-E,-(-a//den)+E)*6/32
    def kernel(x,y,z):
        assert max(abs(x),abs(y),abs(z))<=radius
        return approx(tuple(sorted(map(abs,(x,y,z)))))
    @cache
    def odd(p):
        x,y,z=p
        if y==z: return I(0)
        h=(kernel(x,y+1,z-1)-kernel(x,z+1,y-1))/2
        # Leading low-frequency correction with rigorous angular error.
        d=y-z
        h-=mean*d/3
        t=6*x*x+3*(y+z)**2+d*d+2
        rad=(moment*(2*abs(d))*(1+t)/36).hi
        return h+(I(0,rad) if d>0 else I(-rad,0))
    return odd, (mean,moment)

if __name__=='__main__':
    d,r=green(int(sys.argv[1]) if len(sys.argv)>1 else 32)
    print('Means of r, S*r',r)
    for p in [(0,0,1),(0,1,2),(1,1,2)]: print(p,d(p))
