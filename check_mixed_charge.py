"""Charge current on layer 3 by substitution into the two fixed input layers.
Integer interval first derivatives in the independent coordinates s G(i).
"""
from check_core_split import C, Jet, rat, neg, add, need, Z, box, nb, dirs, flip, lap, balance, verify, Path, sys, lru_cache, subprocess
from check_core_onset import negative
def weights(root,offset):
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

    turn=1-(r*r+bath)/722
    pitch=(1-turn*turn).sqrt()
    td=(2*r-pd)/722
    sd=-turn*td/pitch
    b0=bath.sqrt()
    shell=box | {nb(i,d) for i in box for d,_ in dirs}
    @lru_cache(None)
    def first(i):
        return Jet(b0,{i:pd/(2*b0)})*Jet(turn+C(0,1)*pitch,{i:td+C(0,1)*sd})
    def sq(z):return z.star()*z
    def well(d):
        a=d-361
        return 3*a*a*a*a*a/19**8
    @lru_cache(None)
    def row(i):
        if i not in shell:
            return Jet(0),None,Jet(0),Jet(alpha*alpha*r,{i:-alpha*alpha}),Jet(0)
        c,u,g=reg(i),U(i),lap(wedge,i)
        p=Jet(bath,{i:pd})
        total=sq(c)+sq(u)+p
        u0=table(1,i,0) if i in box else C()
        v=2*u-u0+(-total*u+2*c.star()*g/361)/361
        h=2*c-old(i)+(-(sq(u)+p+well(sq(c)))*c+2*u.star()*g/361-2*lap(reg,i))/361
        b=2*first(i)-Jet(b0,{i:pd/(2*b0)})-total*first(i)/361
        z=-2*first(i).star()*g/(361**2)
        return v,b,z,h,z*b-h*v
    def field(k):return lambda i:row(i)[k]
    def pair(i):
        v,b,z,h,w=row(i)
        p=Jet(r,{i:C(-1)})
        if b is None:
            # The exterior is still the background on layer 2.
            b=first(i)*Jet(turn+C(0,1)*pitch,{i:td+C(0,1)*sd})
        g=lap(field(4),i)
        pc,rc=sq(v)+sq(b),sq(z)+sq(h)
        load=pc+well(rc)
        u=2*v-U(i)+(-(pc+rc)*v+2*h.star()*g/361)/361
        x=2*z+(-load*z-2*b.star()*g/361-2*lap(field(2),i))/361
        c=2*h-reg(i)+(-load*h+2*v.star()*g/361-2*lap(field(3),i))/361
        e=2*b-first(i)+(-(pc+rc)*b-2*z.star()*g/361)/361
        return x*e-c*u,w
    support=shell | {nb(i,d) for i in shell for d,_ in dirs}
    # Assemble only one of the two reflected derivative rows. Values on
    # the symmetry plane are needed for neighbors but their multiplier vanishes.
    def near(i):return flip(i) if i[1]>i[2] else i
    tableW={i:pair(i) for i in sorted(support) if i[1]<=i[2]}
    def derivative(k):
        out={}
        for i,ws in tableW.items():
            if i[1]>=i[2]:continue
            b=sum(w*(d[1]-d[2])*tableW[near(nb(i,d))][k].x for d,w in dirs
                  if d[1]!=d[2] and nb(i,d) in support)/361
            for j,v in ws[k].d.items():
                if j[1]==j[2]:continue
                a=near(j)
                coef=(v.star()*b).i
                out[a]=add(out.get(a,(0,0)),coef if j==a else neg(coef))
        return out
    return derivative(0),derivative(1)
def combine(x,y,minus=False):
    return {a:add(x.get(a,(0,0)),neg(y.get(a,(0,0))) if minus else y.get(a,(0,0))) for a in set(x)|set(y)}
def opposite(x):return {i:neg(v) for i,v in x.items()}
def check(root,t):
    a,b=weights(root,t)
    # Full W3 current, relative to the W2 current. Outward is negative.
    negative(b)
    negative(combine(a,b))
    negative(opposite(combine(a,b,True)))
    return a,b

def main(root):
    subprocess.run([sys.executable,"-B","-S",str(Path(__file__).with_name("check_metric_transfer.py")),str(root)],check=True)
    for t in range(-26,27):
        a,b=check(root,t)
        if t%5==0:print("checked through",t,flush=True)
    print("MIXED_CHARGE_PASS: 53 starts, initial outward, positive change of velocity, net displacement still outward")

if __name__=="__main__":
    main(Path(sys.argv[1]).resolve(strict=True))
