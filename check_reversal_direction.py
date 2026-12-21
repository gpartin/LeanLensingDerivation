"""Cross-check the folded reverse derivative against the complete
directed-link forward product rule, with no symmetry used on the forward side."""
from check_reversal import coefficients, C, rat, need, Z, box, nb, dirs, flip, Path, sys, lru_cache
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
    def directed(f,S):
        out=Expr(0)
        for i in sorted(S):
            a=f(i)[4]
            b=sum((w*(d[1]-d[2]))*f(nb(i,d))[4] for d,w in dirs if d[1]!=d[2])
            out+=a.star()*b
        return (out/722).d[0].i
    return directed(first,shell),directed(second,sides),directed(third,full),directed(fourth,outer),directed(fifth,edge)


def verify(root,t):
    rev=coefficients(root,t)
    direct=forward(root,t)
    for k,(r,d) in enumerate(zip(rev,direct,strict=True)):
        u=(0,0)
        for i,(l,h) in r.items():
            s=weight(i)-weight(flip(i))
            u=add(u,(min(l*s,h*s),max(l*s,h*s)))
        l,h=add(u,neg(d))
        need(l<=0<=h and (d[0]>0 or d[1]<0),"forward mismatch")
        print("full link derivative agrees",k+2,flush=True)
    for bad in [mix(rev[4],rev[0],1,-1),mix(rev[2],rev[0],-2,-3),mix(rev[3],rev[0],-1,-2)]:
        try:confirm(bad,witness(bad))
        except ArithmeticError:pass
        else:raise ArithmeticError("accepted reversed sign")
    print("REVERSE_CHECK_PASS",t)

if __name__=="__main__":
    verify(Path(sys.argv[1]).resolve(strict=True),0)
