"""Fixed-cutoff weak-source certificate. Pure integer interval algebra on the
constant and linear coefficients of the two-layer stencil. No finite-strength
runs, fitting, differencing or time simulation. Run with Python 3.10+.
"""
from functools import cache
from itertools import product
from green_bounds import I, Q, one, green
import sys

class C:
    __slots__=('re','im')
    def __init__(self,re=0,im=0):
        self.re=re if type(re) is I else I(Q*re)
        self.im=im if type(im) is I else I(Q*im)
    def __add__(self,b): return C(self.re+b.re,self.im+b.im)
    def __neg__(self): return C(-self.re,-self.im)
    def __sub__(self,b): return self+(-b)
    def __mul__(self,b):
        if type(b) is C:
            return C(self.re*b.re-self.im*b.im,self.re*b.im+self.im*b.re)
        return C(self.re*b,self.im*b)
    __rmul__=__mul__
    def __truediv__(self,b): return C(self.re/b,self.im/b)
    def conj(self): return C(self.re,-self.im)
    def sq(self): return self.re**2+self.im**2
    def dot(self,b): return self.re*b.re+self.im*b.im

zero=C()
class Jet:
    """v+d*s mod s^2, with the mirror-odd source direction as d."""
    __slots__=('v','d')
    def __init__(self,v=zero,d=zero):
        self.v=v if type(v) is C else C(v)
        self.d=d if type(d) is C else C(d)
    def __add__(self,b):
        if type(b) is not Jet: b=Jet(b)
        return Jet(self.v+b.v,self.d+b.d)
    __radd__=__add__
    def __neg__(self): return Jet(-self.v,-self.d)
    def __sub__(self,b): return self+(-b)
    def __rsub__(self,b): return -self+b
    def __mul__(self,b):
        if type(b) is Jet: return Jet(self.v*b.v,self.d*b.v+self.v*b.d)
        return Jet(self.v*b,self.d*b)
    __rmul__=__mul__
    def __truediv__(self,b): return Jet(self.v/b,self.d/b)
    def conj(self): return Jet(self.v.conj(),self.d.conj())
    def sq(self): return Jet(self.v.sq(),2*self.v.dot(self.d))
    def sqrt(self):
        assert self.v.im.lo==self.v.im.hi==self.d.im.lo==self.d.im.hi==0
        x=self.v.re.sqrt()
        return Jet(x,self.d.re/(2*x))
    def dot1(self,b): return self.d.dot(b.v)+self.v.dot(b.d)

Z=Jet()
R=7565233*one/500000
slope=15*(R**2-361)**4/(19**8)
well=3*(R**2-361)**5/(19**8)
bath=(slope*R**2-well)*2/(3*(1-slope))
K=bath+well
def rotor(k):
    return 1-k/722+(k*(1-k/1444)).sqrt()*C(0,1)/19
def relax(u):
    y=u-361
    return 3*(y*y)*(y*y)*y/(19**8)

def add(i,d): return tuple(a+b for a,b in zip(i,d))
def depth(p): return p[1]+p[2]
def side(p): return p[2]-p[1]
dirs={d:3-sum(map(abs,d)) for d in product((-1,0,1),repeat=3) if 1<=sum(map(abs,d))<=2}
lead=(0,1,1)
screen=tuple(add(lead,d) for d in dirs if depth(d)==1)
E=set(screen)|{add(i,d) for i in screen for d in dirs}
assert len(screen)==6 and sum(dirs.values())==24
triple=(Z,Z,Z)

def proof(G,cosine,*,third_only=False,through=14,audit_links=False):
    # e in [0,pi], j=(0,1,-1), rear site j-(0,1,1). Phase multiples at the two tips.
    sine=(one-cosine**2).sqrt()
    rear=C(cosine**2-sine**2,-2*cosine*sine)
    tr=[one,cosine,2*cosine**2-one]
    symbol=sum(2*w*(1-tr[abs(depth(d))]) for d,w in dirs.items())
    delay=C(1-symbol/722,-(symbol*(1-symbol/1444)).sqrt()/19)
    assert delay.sq().lo<=Q<=delay.sq().hi
    # Coordinates ordered as transverse chi, axial chi, transverse psi, axial psi.
    @cache
    def inputs(i):
        if depth(i)<=0:
            if i in [(0,0,0),(0,-1,-1)]:
                u=rear if depth(i)<0 else C(1)
                a=Jet((360*one).sqrt())
                return ((Jet(u),a,Z,Z),(Jet(delay*u),a,Z,Z))
            return ((Z,Jet(19),Z,Z),)*2
        # The origin is on the prepared side. The point Laplacian is zero here.
        g=G(i)
        c=Jet(R,-g)
        pop=Jet(bath,2*R*slope*g)
        p=pop.sqrt()
        return ((Z,c,Z,p),(Z,c*rotor(Jet(K)),Z,p*rotor(c.sq()+pop)))
    def old(i): return inputs(i)[0]
    def now(i): return inputs(i)[1]
    @cache
    def wedge(x):
        a,c,p,b=x
        return a*b-c*p
    def force(layer,i):
        a,c,p,b=layer(i)
        l0,l2,g=24*a,24*c,24*wedge(layer(i))
        for d,w in dirs.items():
            x=layer(add(i,d))
            l0,l2,g=l0-w*x[0],l2-w*x[1],g-w*wedge(x)
        rho=a.sq()+c.sq()
        eta=p.sq()+b.sq()
        r=eta+relax(rho)
        k=rho+eta
        return (-r*a-2*b.conj()*g/361-2*l0,-r*c+2*p.conj()*g/361-2*l2,
                -k*p+2*c.conj()*g/361,-k*b-2*a.conj()*g/361)
    # Exact composition of the same two-input polynomial, shared by all
    # cutoff expressions. Reflection in x preserves both coefficients.
    # Exchanging y,z preserves the constant term and negates the odd term.
    def compose(prev,mid):
        @cache
        def core(i):
            return tuple(2*v-u+f/361 for u,v,f in zip(prev(i),mid(i),force(mid,i)))
        @cache
        def reverse(i):
            return tuple(Jet(j.v,-j.d) for j in core(i))
        def result(i):
            x,y,z=i
            if y<z: return reverse((abs(x),z,y))
            return core((abs(x),y,z))
        return result
    second=compose(old,now)
    third=compose(now,second)
    def rows(layer):
        sums={p:triple for p in E}
        for i in screen:
            for d,w in dirs.items():
                if side(d)==0: continue
                j=add(i,d)
                for l,k,sign in ((i,j,1),(j,i,-1)):
                    x=layer(l)
                    y=layer(k)
                    a=wedge(y)/361
                    f=(y[0], x[3].conj()*a, -x[1].conj()*a)
                    sums[l]=tuple(t+sign*side(d)*w*v/2 for t,v in zip(sums[l],f))
        return sums
    # The three gathered rows are exactly SiteForces.rows at beta = 0.
    loads=rows(third)
    v={}
    for i in E:
        f=force(third,i)
        a,c,p,b=second(i)
        x,y,z,t=third(i)
        v[i]=(f[0]/361,2*(x-a)+f[0]/361,2*(z-p)+f[2]/361)
    receiver=4*R*(361*slope+bath*(slope-1))/(361**2)
    alt=R*slope*(361+bath+R**2)/(361**2)
    def early(m,n):
        return (4*one/(361**3))*sum(2*w*w*(m*G(add(lead,d))+n*G(d))
            for d,w in dirs.items() if depth(d)==1 and side(d)==1)
    X=early(receiver,alt)
    Y=early(2*R*slope/361,R*slope/361)
    def check(a,b):
        assert max(a.lo,b.lo)<=min(a.hi,b.hi), (a,b)
    s2=rows(second)
    analytic=I(0)
    direct=I(0)
    direct3=I(0)
    signed=I(0)
    # Independent identities for the early signal and the third reading.
    for i in E:
        ch=third(i)[0]-now(i)[0]
        ps=third(i)[2]-now(i)[2]
        l,u,w=s2[i]
        analytic+=(l+u).dot1(ch)+w.dot1(ps)
        direct+=l.dot1(third(i)[0])
        l,u,w=loads[i]
        direct3+=l.dot1(v[i][0])
        signed+=(l+u).dot1(v[i][1])+w.dot1(v[i][2])
    check(analytic,-X)
    check(direct,-Y)
    J=sum(sum(x.dot1(y) for x,y in zip(loads[i],v[i])) for i in E)
    check(J-2*Y,signed)
    def norm(rows,columns,which):
        return sum(getattr(x[k],which).sq() for x in rows.values() for k in columns).sqrt()
    def envelope(cols,cols2):
        return norm(loads,cols,'d')*norm(v,cols2,'v')+norm(loads,cols,'v')*norm(v,cols2,'d')
    cap=envelope(range(3),range(3))
    # Keep only the rows unchanged under arbitrary beta and mu.
    floor=envelope([1,2],[2])
    def reading(prev,mid):
        work=I(0)
        for i,(l,u,w) in rows(mid).items():
            f=force(mid,i)
            work+=(l+u).dot1(2*(mid(i)[0]-prev(i)[0])+f[0]/361)
            work+=w.dot1(2*(mid(i)[2]-prev(i)[2])+f[2]/361)
        if not audit_links: return work
        # Independent current from the original oriented feeds (Current.lean).
        # No gathered rows or substitution for the centered displacement.
        nxt=compose(prev,mid)
        def feed(i,j):
            a,c,p,b=mid(i)
            h=wedge(mid(j))/361
            dc=nxt(i)[0]-prev(i)[0]
            dp=nxt(i)[2]-prev(i)[2]
            return (mid(j)[0]+b.conj()*h).dot1(dc)-(c.conj()*h).dot1(dp)
        raw=I(0)
        for i in screen:
            for d,w in dirs.items():
                j=add(i,d)
                raw+=side(d)*w*(feed(i,j)-feed(j,i))/2
        check(raw,work)
        return I(max(raw.lo,work.lo),min(raw.hi,work.hi))
    cumulative=J-2*Y-X
    later={}
    prev,mid=second,third
    for tick in range(4,4 if third_only else through+1):
        prev,mid=mid,compose(prev,mid)
        delta=reading(prev,mid)
        cumulative+=delta
        later[tick]=(delta/X,cumulative/X)
        print(tick,*later[tick],flush=True)
    return dict(later=later,X=X,Y_X=Y/X, cap_X=cap/X, all_choices_floor_X=floor/X,
                D_X=direct3/X, M_X=(J-direct3)/X, joint_X=J/X,
                third_X=(J-2*Y)/X, total_X=(J-2*Y-X)/X)
if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('m',nargs='?',type=int,default=128,choices=(32,64,128))
    parser.add_argument('--third',action='store_true',help='check three phase choices at update 3 only')
    args=parser.parse_args()
    m=args.m
    G,err=green(m)
    print('Means of r, S*r',err,flush=True)
    # On this side of the cut the mirror-odd profile is harmonic.
    for i in [(0,0,1),(1,1,2),(0,1,3),(2,-2,3)]:
        error=24*G(i)-sum(w*G(add(i,d)) for d,w in dirs.items())
        assert error.lo<=0<=error.hi
    if args.third:
        for label,c in [('0',one),('pi/3',one/2),('pi/2',I(0))]:
            result=proof(G,c,third_only=True)
            print(label,result)
            assert result['third_X'].hi < -7*Q and result['all_choices_floor_X'].lo>126*Q
        sys.exit(0)
    print('tick, reading / X, running total / X',flush=True)
    result=proof(G,one/2)
    later=result.pop('later')
    print('pi/3',result,flush=True)
    if m>=64:
        assert result['all_choices_floor_X'].lo>129*Q
        assert result['third_X'].hi< -7*Q
        for t in range(4,14 if m>=128 else 12):
            assert all(v.hi<0 for v in later[t])
    if m==128:
        assert later[14][1].hi < -31500*Q
        assert result['D_X'].hi < 0 and result['M_X'].hi < 0
        assert -74612*Q < 10000*result['third_X'].lo
        assert 10000*result['third_X'].hi < -74611*Q
