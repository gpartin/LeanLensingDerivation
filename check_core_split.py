"""Split after deformation. Algebraic layer-three bounds from the archived input pair.
No fitted source, finite-strength samples or time stepping. Run with the Metric archive.
"""
from check_core_onset import folded,negative,weights
import subprocess
from pathlib import Path
from functools import lru_cache
import sys
from check_mixed_onset import C, Jet, rat, neg, add, need, Z, box, nb, dirs, flip, lap, balance, verify

def variations(root,offset):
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
        return sq(u),p*p-sq(c)-sq(x),sq(v),p*p-rc
    support=shell | {nb(i,d) for i in shell for d,_ in dirs}
    return pair,support

# Independent unperturbed calculation on the D4 symmetry classes.
"""Control markers after the first deformation, by direct two-layer substitution."""
def certificate(root,offset=0):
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
    turn=1-(r*r+bath)/722
    b0=bath.sqrt()
    b1=b0*(turn+C(0,1)*(1-turn*turn).sqrt())
    def canon(i):
        x,y,z=i
        return x,min(abs(y),abs(z)),max(abs(y),abs(z))
    def U(i):
        return a*table(1,i,1) if i in box else C()
    def R(i):
        return table(0,i,1) if i in box else alpha*r
    def sq(z):return z.star()*z
    def W(i):return -R(i)*U(i)
    @lru_cache(None)
    def row(i):
        c,u,g=R(i),U(i),lap(W,i)
        pc,rc=sq(u),sq(c)
        total=rc+pc+bath
        radial=3*(rc-361)**5/19**8
        u0=table(1,i,0) if i in box else C()
        c0=table(0,i,0) if i in box else r
        v=2*u-u0+(-total*u+(2*c.star()*g)/361)/361
        h=2*c-c0+(-(pc+bath+radial)*c+(2*u.star()*g)/361-2*lap(R,i))/361
        b=2*b1-b0-total*b1/361
        z=-2*b1.star()*g/(361**2)
        return v,b,z,h,z*b-h*v
    def field(k):return lambda i:row(canon(i))[k]
    @lru_cache(None)
    def pair(i):
        v,b,z,h,w=row(i)
        g=lap(field(4),i)
        pc,rc=sq(v)+sq(b),sq(z)+sq(h)
        load=pc+3*(rc-361)**5/19**8
        u=2*v-U(i)+(-(pc+rc)*v+2*h.star()*g/361)/361
        x=2*z+(-load*z-2*b.star()*g/361-2*lap(field(2),i))/361
        c=2*h-R(i)+(-load*h+2*v.star()*g/361-2*lap(field(3),i))/361
        return sq(u).r,(r*r-sq(c)-sq(x)).r
    shell=box | {nb(i,d) for i in box for d,_ in dirs}
    support=shell | {nb(i,d) for i in shell for d,_ in dirs}
    return {i:pair(canon(i)) for i in sorted(support)}

def check(root,t):
    d=certificate(root,t)
    j=max(d,key=lambda i:d[i][0][0])
    need(j[1:]==(0,0) and abs(j[0])<=1,"central matter peak")
    need(d[j][0][0]>max(0,max(v[0][1] for i,v in d.items() if i!=j)),"strict peak")
    corners={(x,y,z) for x in [-4,4] for y in [-1,1] for z in [-1,1]}
    gap=max(d[i][1][0] for i in corners)-max(v[1][1] for i,v in d.items() if i not in corners)
    need(gap>0,"depression confined to corners")
    need(min(v[1][0] for i,v in d.items() if i in corners)>0,"positive deficit")
    for k in [0,1]:
        need(sum(v[k][0] for v in d.values())>0,"normalization")
    for y in [-1,0,1]:
        for z in [-1,0,1]:
            if y or z:
                need(d[(j[0],y,z)][1][0]>d[j][1][1],"local loss of joint maximum")
    prev=weights(root,t)
    old=max(prev,key=lambda i:prev[i][0].x.r[0])
    for k in [0,1]:
        need(old[1:]==(0,0) and prev[old][k].x.r[0]>max(0,max(
            v[k].x.r[1] for i,v in prev.items() if i!=old)),"preceding joint peak")
    pair,S=variations(root,t)
    need(S==set(d) and all(flip(i) in S for i in S),"reflected support")
    # Each near-minus-far pair contributes the derivative of the near
    # reading, folded against the antisymmetric kernel, exactly once.
    v=[{},{}]
    for i in sorted(S):
        if i[1]>=i[2]:continue
        scale=i[2]-i[1]
        a=pair(i)
        for k,f in enumerate(a[:2]):
            l,h=add(f.x.r,neg(d[i][k]))
            need(l<=0<=h,"control cross-check")
            x=folded(f.d)
            for q,(lo,hi) in x.items():
                v[k][q]=add(v[k].get(q,(0,0)),(lo*scale,hi*scale))
            if i in box and i[0] in {j[0],old[0]}:
                negative(x if k else {q:neg(b) for q,b in x.items()})
                negative(folded(a[k+2].d))
    # Full normalized centers have these signs because each unperturbed
    # numerator is zero by symmetry and each denominator is positive.
    negative({q:neg(b) for q,b in v[0].items()})
    negative(v[1])
    return old[0],j[0],gap

def main(root):
    subprocess.run([sys.executable,"-B","-S",str(Path(__file__).with_name("check_metric_transfer.py")),str(root)],check=True)
    records=[]
    for t in range(-26,27):
        records.append(check(root,t))
        if t%5==0:print("checked through",t,flush=True)
    print("CORE_SPLIT_PASS: 53 disjoint peak sets, 53 inward matter and 53 outward regulator moments")
    print("Longitudinal changes:",[(n-26,a,b) for n,(a,b,_) in enumerate(records) if a!=b])
    print("Minimum corner gap exceeds",min(g for _,_,g in records)*1000//Z,"thousandths")

if __name__=="__main__":
    main(Path(sys.argv[1]).resolve(strict=True))
