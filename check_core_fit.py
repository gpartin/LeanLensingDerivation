"""Linear translation and shape response. Shared field expressions from check_reversal.py."""
from check_mixed_charge import C,rat,add,neg,need,Z,box,nb,dirs,flip,Path,sys,lru_cache,subprocess
from check_charge_turn import witness,confirm,mix

def coefficients(root,offset):
    tape=[]
    class Expr:
        __slots__="x","links","c"
        def __init__(self,x,*links):
            self.x=C(x) if type(x) is int else x
            self.links=links
            self.c=None
            if links:tape.append(self)
        def __neg__(self):return Expr(-self.x,(self,-1))
        def __add__(self,v):
            if type(v) is Expr:return Expr(self.x+v.x,(self,1),(v,1))
            return Expr(self.x+v,(self,1))
        __radd__=__add__
        def __sub__(self,v):return self+(-v)
        def __rsub__(self,v):return (-self)+v
        def __mul__(self,v):
            if type(v) is Expr:return Expr(self.x*v.x,(self,v.x),(v,self.x))
            return Expr(self.x*v,(self,v))
        __rmul__=__mul__
        def __truediv__(self,v):return self*C(v).reciprocal()
        def star(self):return Expr(self.x.star(),(self,None))
        def feed(self,c):self.c=c if self.c is None else self.c+c
        def back(self):
            if self.c is None:return
            for child,m in self.links:
                child.feed(self.c.star() if m is None else
                           self.c if m==1 else -self.c if m==-1 else self.c*m)
            self.c=None
    source={}
    def var(i):
        if i[1]==i[2]:return Expr(0)
        if i[1]>i[2]:return -var(flip(i))
        if i not in source:source[i]=Expr(0)
        return source[i]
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
    b0=bath.sqrt()
    def grow(D):return D | {nb(i,d) for i in D for d,_ in dirs}
    shell=grow(box)
    sides=grow(shell)
    full=grow(sides)
    def pack(v,b,z,h):return v,b,z,h,z*b-h*v
    @lru_cache(None)
    def bathrow(i,n):
        h=var(i)
        step=turn+C(0,1)*pitch
        return (Expr(0),b0*(step**n)+h*(pd/(2*b0)*(step**n)+
            (n*b0*(step**(n-1))*(td+C(0,1)*sd) if n else 0)),Expr(0),
            (r-h)*(alpha**n),Expr(0))
    @lru_cache(None)
    def input0(i):
        if i not in box:return bathrow(i,0)
        return pack(Expr(table(1,i,0)),bathrow(i,0)[1],Expr(0),Expr(table(0,i,0)))
    @lru_cache(None)
    def input1(i):
        if i not in box:return bathrow(i,1)
        return pack(Expr(a*table(1,i,1)),bathrow(i,1)[1],Expr(0),Expr(table(0,i,1)))
    def lap(f,i,k):
        elems=[(f(nb(i,d))[k],-w) for d,w in dirs]+[(f(i)[k],24)]
        return Expr(sum(z.x*w for z,w in elems),*elems)
    def square(z):return z.star()*z
    def substitute(x,y,i):
        # Native planar rows. The two regulator components both enter the well.
        u0,e0,x0,c0,_=x(i)
        v,b,z,h,_=y(i)
        g=lap(y,i,4)
        p=square(v)+square(b)
        q=square(z)+square(h)
        l=q-361
        m=p+3*l*l*l*l*l/19**8
        u=2*v-u0+(-(p+q)*v+2*h.star()*g/361)/361
        e=2*b-e0+(-(p+q)*b-2*z.star()*g/361)/361
        X=2*z-x0+(-m*z-2*b.star()*g/361-2*lap(y,i,2))/361
        c=2*h-c0+(-m*h+2*v.star()*g/361-2*lap(y,i,3))/361
        return pack(u,e,X,c)
    @lru_cache(None)
    def first(i):return substitute(input0,input1,i) if i in shell else bathrow(i,2)
    @lru_cache(None)
    def second(i):return substitute(input1,first,i) if i in sides else bathrow(i,3)
    @lru_cache(None)
    def third(i):return substitute(first,second,i) if i in full else bathrow(i,4)
    outer=grow(full)
    @lru_cache(None)
    def fourth(i):return substitute(second,third,i) if i in outer else bathrow(i,5)
    edge=grow(outer)
    @lru_cache(None)
    def fifth(i):return substitute(third,fourth,i) if i in edge else bathrow(i,6)
    def row(f,S):
        # A positive unit step is e=(0,-1,1). Include the zero-extended
        # control's shifted supports in the denominator, even outside S.
        e=(0,-1,1)
        me=(0,1,-1)
        extended=S | {nb(i,d) for i in S for d in (e,me)}
        def canon(i):return i if i[1]<=i[2] else flip(i)
        @lru_cache(None)
        def density(i):
            if i not in S:return C()
            v=f(canon(i))[0].x
            return C((v.star()*v).r)
        def D(i):return (density(nb(i,me))-density(nb(i,e)))/2
        total=sum(density(i) for i in S)
        den=sum(D(i)*D(i) for i in extended)
        need(total.r[0]>0 and den.r[0]>0,"vanishing profile")
        # The shift derivative conserves mass and has first moment equal to mass.
        def label(i):return C(i[2]-i[1])/2
        z=sum(D(i) for i in extended)
        gap=sum(label(i)*D(i) for i in extended)-total
        need(z.r[0]<=0<=z.r[1] and gap.r[0]<=0<=gap.r[1],"orientation")
        def pull(weight):
            for i in sorted(S):
                if i[1]>=i[2]:continue
                v=f(i)[0]
                v.feed(2*weight(i)*v.x.star())
            for t in reversed(tape):t.back()
            out={i:v.c.r for i,v in source.items() if v.c is not None}
            for v in source.values():v.c=None
            return out
        return pull(lambda i:D(i)/den),pull(lambda i:label(i)/total)
    return [row(f,S) for f,S in [(first,shell),(second,sides),(third,full),(fourth,outer),(fifth,edge)]]

def conclusions(rows):
    (a,b,c,d,e),(p,q,r,s,t)=zip(*rows)
    def minus(x):return mix(x,x,-1,0)
    def second(x,y,z):return mix(mix(x,y,1,-2),z,1,1)
    # Each returned derivative must be strictly positive.
    return {
        'fit2 outward':minus(a),'fit3 inward':b,'fit4 inward':c,
        'fit5 outward':minus(d),'fit6 inward':e,
        'profile5 outward':minus(s),'profile6 inward':t,
        'shape5 inward':mix(s,d,1,-1),'shape6 outward':mix(e,t,1,-1),
        'fit 135':minus(mix(b,d,-2,1)), 'fit 246':minus(second(a,c,e)),
        'center 135':minus(mix(q,s,-2,1)),'center 246':minus(second(p,r,t)),
        'fit 456':second(c,d,e),'center 456':second(r,s,t)
    }

def check(root,t):
    import gc
    rows=coefficients(root,t)
    gc.collect()
    import check_charge_turn as cc
    # Both radii fit in the same source-free domain at B >= 50.
    # Keep the original first batch and use smaller integer witnesses
    # for the remaining offsets. No frequency or field input changes.
    saved=cc.R
    try:
        for label,x in conclusions(rows).items():
            cc.R=48 if t in {0,26,-26,-25,-24,-23} else 18
            try:confirm(x,witness(x))
            except ArithmeticError as exc:
                if cc.R==48:raise ArithmeticError((t,label,str(exc))) from exc
                cc.R=48
                confirm(x,witness(x))
    finally:
        cc.R=saved
    return True

if __name__=="__main__":
    root=Path(sys.argv[1]).resolve(strict=True)
    subprocess.run([sys.executable,"-B","-S",str(Path(__file__).with_name("check_metric_transfer.py")),str(root)],check=True)
    import gc
    gc.disable()
    for t in [0,26,-26]+[k for k in range(-25,26) if k]:
        check(root,t)
        print("pass",t,flush=True)
    print("CORE_FIT_PASS 53 starts, B >= 50")
