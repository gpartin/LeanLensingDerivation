"""Independent full-support derivative check in a nonsymmetric direction."""
from check_core_fit import coefficients, C, rat, need, Z, box, nb, dirs, flip, Path, sys, lru_cache
from check_mixed_onset import Jet as Expr, lap, add, neg
from check_charge_turn import confirm, witness, mix

def weight(i):
    x,y,z=i
    return (3*x*x+5*y-7*z+11*x*y+9*y*z+2*x*z*z)%29-14

def forward(root,offset):
    def var(i):return Expr(0,{0:C(weight(i))})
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
        return sum(w*(f(i)[k]-f(nb(i,d))[k]) for d,w in dirs)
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
    def verify_row(f,S):
        # Every site, no reflection reduction. Compare both observables
        # via the full product rule against the folded adjoint.
        e=(0,-1,1)
        me=(0,1,-1)
        P=S | {nb(i,d) for i in S for d in (e,me)}
        intens={i:square(f(i)[0]) for i in S}
        def ctrl(i):return C(intens[i].x.r) if i in S else C()
        D={i:(ctrl(nb(i,me))-ctrl(nb(i,e)))/2 for i in P}
        total=sum(C(v.x.r) for v in intens.values())
        norm=sum(d*d for d in D.values())
        def extract(settings):
            return sum(a*intens[i].d.get(0,C()) for i,a in settings).r
        return (extract((i,D[i]/norm) for i in S),
                extract((i,C(i[2]-i[1])/(2*total)) for i in S))
    return [verify_row(f,S) for f,S in [(first,shell),(second,sides),(third,full),(fourth,outer),(fifth,edge)]]

def verify(root):
    import gc
    gc.disable()
    rev=coefficients(root,0)
    gc.collect()
    direct=forward(root,0)
    for k,(rs,ds) in enumerate(zip(rev,direct,strict=True)):
        for r,d in zip(rs,ds,strict=True):
            u=(0,0)
            for i,(l,h) in r.items():
                w=weight(i)-weight(flip(i))
                u=add(u,(min(l*w,h*w),max(l*w,h*w)))
            l,h=add(u,neg(d))
            need(l<=0<=h and (d[0]>0 or d[1]<0),"full derivative mismatch")
        print("full profile and center derivatives agree",k+2,flush=True)
    from check_core_fit import conclusions
    for label in ['fit 246','fit 456','shape5 inward','shape6 outward']:
        x=conclusions(rev)[label]
        bad={i:neg(b) for i,b in x.items()}
        try:confirm(bad,witness(bad))
        except ArithmeticError as exc:
            need('lower bound' in str(exc),'negative test must fail on sign')
        else:raise ArithmeticError("accepted reversed sign")
    print("CORE_FIT_DIRECTION_PASS")

if __name__=="__main__":
    verify(Path(sys.argv[1]).resolve(strict=True))
