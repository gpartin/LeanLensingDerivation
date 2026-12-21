"""Integer interval certificate for the first mixed weak transverse response.
No time stepping. The polynomial evaluated here is the instantaneous
second-layer current functional of the two launch layers.
"""
import sys
from pathlib import Path
from itertools import product
from math import isqrt
from collections import defaultdict
from functools import lru_cache
import subprocess

Z = 10**32

def need(p, label):
    if not p:
        raise ArithmeticError(label)

def iv(a, b=None):
    return (a, a if b is None else b)

def add(a,b):
    return (a[0]+b[0],a[1]+b[1])

def neg(a):
    return (-a[1],-a[0])

def times(a,b):
    p = (a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1])
    return min(p)//Z,-(-max(p)//Z)

def inv(a):
    need(a[0]>0,"denominator")
    return (Z*Z//a[1],-(-Z*Z//a[0]))

def rat(a,b=1):
    return (Z*a//b,-(-Z*a//b))

class C:
    def __init__(self,r=0,i=0):
        self.r = rat(r) if type(r) is int else r
        self.i = rat(i) if type(i) is int else i

    def __neg__(self):
        return C(neg(self.r),neg(self.i))

    def __add__(self,b):
        if type(b) is int:
            b=C(b)
        if type(b) is not C:
            return NotImplemented
        return C(add(self.r,b.r),add(self.i,b.i))
    __radd__=__add__

    def __sub__(self,b):
        return self + (-b)
    def __rsub__(self,b):
        return -self + b

    def __mul__(self,b):
        if type(b) is int:
            b=C(b)
        if type(b) is not C:
            return NotImplemented
        return C(add(times(self.r,b.r),neg(times(self.i,b.i))),
                 add(times(self.r,b.i),times(self.i,b.r)))
    __rmul__=__mul__

    def reciprocal(self):
        need(self.i==(0,0),"nonreal denominator")
        return C(inv(self.r))

    def __truediv__(self,b):
        return self*(C(b) if type(b) is int else b).reciprocal()

    def __pow__(self,n):
        need(type(n) is int and n>=0,"power")
        return C(1) if n==0 else self*(self**(n-1))

    def sqrt(self):
        need(self.i==(0,0) and self.r[0]>0,"square root")
        return C((isqrt(self.r[0]*Z),isqrt(self.r[1]*Z)+1))

    def star(self):
        return C(self.r,neg(self.i))

class Jet:
    """Value and linear coefficients of independent local source strengths."""
    def __init__(self,x,d=None):
        self.x = C(x) if type(x) is int else x
        self.d = {} if d is None else d

    def __neg__(self):
        return Jet(-self.x,{i:-v for i,v in self.d.items()})

    def __add__(self,b):
        if type(b) is not Jet:
            b=Jet(b)
        d=dict(self.d)
        for i,v in b.d.items():
            d[i]=d.get(i,0)+v
        return Jet(self.x+b.x,d)
    __radd__=__add__
    def __sub__(self,b):
        return self + (-b)
    def __rsub__(self,b):
        return -self + b

    def __mul__(self,b):
        if type(b) is not Jet:
            b=Jet(b)
        d={i:v*b.x for i,v in self.d.items()}
        for i,v in b.d.items():
            d[i]=d.get(i,0)+self.x*v
        return Jet(self.x*b.x,d)
    __rmul__=__mul__
    def __truediv__(self,b):
        return self*C(b).reciprocal()
    def star(self):
        return Jet(self.x.star(),{i:v.star() for i,v in self.d.items()})

dirs = [(d,3-sum(t*t for t in d)) for d in product((-1,0,1),repeat=3)
        if sum(t*t for t in d) in (1,2)]
need(len(dirs)==18 and sum(w for _,w in dirs)==24,"stencil")
box=set(product(range(-4,5),range(-1,2),range(-1,2)))
def nb(i,d):
    return (i[0]+d[0],i[1]+d[1],i[2]+d[2])
def flip(i):
    return (i[0],i[2],i[1])

def lap(f,i):
    return sum(w*(f(i)-f(nb(i,d))) for d,w in dirs)

def weights(root,offset=0):
    sys.path.insert(0,str(root/"travel"))
    from equations import D,AD,AR,AI
    from verify import CENTER,RADIUS
    from geometry import sample
    X=[int(x) for x in CENTER.read_text(encoding="ascii").splitlines()]
    need(RADIUS==10**20,"enclosure")
    a=C(rat(AR,AD),rat(AI,AD))
    def table(f,i,t):
        def disk(k):
            return (rat(k,D)[0]-Z//RADIUS,rat(k,D)[1]+Z//RADIUS)
        r,v=sample(X,f,*i,t+offset)
        return 19*C(disk(r),disk(v))

    r=C(7565233)/500000
    slope=15*(r*r-361)**4/19**8
    well=3*(r*r-361)**5/19**8
    bath=(slope*r*r-well)/(3*(1-slope)/2)
    K=bath+well
    alpha=1-K/722+C(0,1)*(K*(1-K/1444)).sqrt()/19
    pd=2*r*slope
    turn=1-(r*r+bath)/722
    pitch=(1-turn*turn).sqrt()
    td=(2*r-pd)/722
    sd=-turn*td/pitch

    @lru_cache(None)
    def reg(i):
        return Jet(table(0,i,1)) if i in box else Jet(alpha*r,{i:-alpha})
    def old(i):
        return Jet(table(0,i,0)) if i in box else Jet(r,{i:C(-1)})
    @lru_cache(None)
    def U(i):
        return a*table(1,i,1) if i in box else C()
    @lru_cache(None)
    def wedge(i):
        return -reg(i).x*U(i) if i in box else C()

    @lru_cache(None)
    def area(i):
        # W[1] on the new layer. Only this component survives in the plane.
        c,u,g=reg(i),U(i),lap(wedge,i)
        p=Jet(bath,{i:pd})
        t=Jet(turn,{i:td})
        h=Jet(pitch,{i:sd})
        pc=u.star()*u
        rc=c.star()*c
        total=rc+pc+p
        load=rc-361
        radial=3*load*load*load*load*load/19**8
        u0=table(1,i,0) if i in box else C()
        transverse=2*u-u0+(-total*u+(2*c.star()*g)/361)/361
        axial=2*c-old(i)+(-(pc+p+radial)*c+(2*u.star()*g)/361-2*lap(reg,i))/361
        induced=(-2*g*p)*(2-total/361-t+C(0,1)*h)/(361**2)
        return induced-axial*transverse

    active=box | {nb(i,d) for i in box for d,_ in dirs}
    # Differentiate the complete directed charge moment. u = (z-y)/2.
    # The first-layer current and the charge denominator are source independent.
    drift=Jet(0)
    for i in sorted(active):
        for d,w in dirs:
            j=nb(i,d)
            if j in active and d[1]!=d[2]:
                drift+=w*(d[1]-d[2])*area(i).star()*area(j)/722
    # Cross-check without canceling the axial phases. Use the four
    # nontrivial vector rows directly, then the sitewise continuity law.
    @lru_cache(None)
    def direct(i):
        root=bath.sqrt()
        b0=Jet(root,{i:pd/(2*root)})
        b=b0*Jet(turn+C(0,1)*pitch,{i:td+C(0,1)*sd})
        u=U(i)
        c=reg(i)
        u0=table(1,i,0) if i in box else C()
        dens=b.star()*b+u.star()*u
        rc=c.star()*c
        g=lap(wedge,i)
        w=rc-361
        p0=2*u-u0+(-(dens+rc)*u+2*c.star()*g/361)/361
        p2=2*b-b0-(dens+rc)*b/361
        c0=-2*b.star()*g/(361**2)
        c2=2*c-old(i)+(-(dens+3*w*w*w*w*w/19**8)*c+2*u.star()*g/361-2*lap(reg,i))/361
        return c0*p2-c2*p0

    second=Jet(0)
    for i in sorted(active):
        div=sum(w*direct(nb(i,d)) for d,w in dirs if nb(i,d) in active)
        second+=(i[2]-i[1])*direct(i).star()*div/361
    need(second.x.i[0]<=0<=second.x.i[1],"direct control")
    need(drift.d.keys()==second.d.keys(),"derivative domain")
    for i,v in drift.d.items():
        lo,hi=add(v.i,neg(second.d[i].i))
        need(lo<=0<=hi,"current/continuity disagreement")
    need(drift.x.i[0]<=0<=drift.x.i[1],"reference symmetry")
    for i,v in drift.d.items():
        z=add(v.i,drift.d[flip(i)].i)
        need(z[0]<=0<=z[1],"reflection consistency")
    return {i:v.i for i,v in drift.d.items() if i[1]<i[2]}

def balance(x,T=24):
    # Off the pole, (24+cross) d[i] = sum w*d[j] for neighbors
    # strictly on the same side. Distribute only negative coefficients.
    c=defaultdict(int,{i:v[1] for i,v in x.items()})
    acc=defaultdict(int)
    for n in range(T):
        if max(c.values())<=0: break
        for i in sorted(list(c)):
            y,z=i[1:]
            if c[i]>=0 or abs(i[0])>7 or max(abs(y),abs(z))>5: continue
            div=24+int(z-y==1)
            t=(-c[i])//div
            c[i]+=div*t
            acc[i]+=t
            for d,w in dirs:
                j=nb(i,d)
                if j[1]<j[2]: c[j]-=w*t
    return n,c,acc

def verify(x,c,acc):
    # Verify the witness independently in the full space by adding
    # multiples of 6 L d = 24d - sum w*d_neighbor = 0. For the near
    # half d(i)=G(i)-G(mirror i)>0. Fold any term on the far half.
    check=defaultdict(int,{i:v[1] for i,v in x.items()})
    need(all(max(abs(y),abs(z))<=4 for _,y,z in x),"source separation")
    for i,t in acc.items():
        need(i[1]<i[2] and max(abs(i[1]),abs(i[2]))<=5,"harmonic region")
        check[i]+=24*t
        for d,w in dirs:
            j=nb(i,d)
            if j[1]<j[2]:
                check[j]-=w*t
            elif j[1]>j[2]:
                check[flip(j)]+=w*t
    need(check==c,"harmonic certificate identity")
    need(all(i[1]<i[2] and max(abs(i[1]),abs(i[2]))<=6 for i in check),"half space")
    need(max(check.values())<=0 and min(check.values())<0,"outward sign")

def main():
    root=Path(sys.argv[1]).resolve(strict=True)
    # Replay the prior root and strict charge checks, including the
    # prescribed inverse, before consuming any of the coefficient bounds.
    subprocess.run([sys.executable,"-B","-S",str(Path(__file__).with_name("check_metric_transfer.py")),str(root)],check=True)
    counts=[]
    for t in range(-26,27):
        x=weights(root,t)
        n,c,acc=balance(x)
        verify(x,c,acc)
        counts.append(n)
        if t==0:
            print("Origin zero: %d positive and %d negative near-side coefficients before harmonic reduction"
                  % (sum(l>0 for l,u in x.values()),sum(u<0 for l,u in x.values())),flush=True)
    print("MIXED_ONSET_OUTWARD_PASS: %d centered launch offsets, B >= 7, max %d reductions" %
          (len(counts),max(counts)))

if __name__ == "__main__":
    main()
