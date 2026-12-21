"""First variation of two core markers on the mixed launch, no trajectory simulation."""
import subprocess
from pathlib import Path
from functools import lru_cache
import sys
from check_mixed_onset import C, Jet, rat, neg, add, need, Z, box, nb, dirs, flip, lap, balance, verify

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
    def markers(i):
        # Nonzero rows Psi[0], chi[2] and |chi[0]|^2 from the native update.
        c,u,g=reg(i),U(i),lap(wedge,i)
        p=Jet(bath,{i:pd})
        pc=u.star()*u
        rc=c.star()*c
        total=rc+pc+p
        load=rc-361
        radial=3*load*load*load*load*load/19**8
        u0=table(1,i,0) if i in box else C()
        transverse=2*u-u0+(-total*u+(2*c.star()*g)/361)/361
        axial=2*c-old(i)+(-(pc+p+radial)*c+(2*u.star()*g)/361-2*lap(reg,i))/361
        raw=-axial.star()*axial-4*p*g.star()*g/(361**4)
        radius=Jet(r,{i:C(-1)})
        return transverse.star()*transverse,raw+radius*radius,raw,(transverse.x.star()*u).r
    active=box | {nb(i,d) for i in box for d,_ in dirs}
    return {i:markers(i) for i in sorted(active)}

def negative(x):
    _,c,a=balance(x)
    verify(x,c,a)

def folded(d):
    # Coefficients of G(i)-G(flip i) for a single near-minus-far contrast.
    return {a:add(d.get(a,C()).r,neg(d.get(flip(a),C()).r))
            for a in set(d)|{flip(j) for j in d} if a[1]<a[2]}

def check(root,t):
    y=weights(root,t)
    j=max(y,key=lambda i:y[i][0].x.r[0])
    need(j[1:]==(0,0),"axis")
    exceptions=[]
    for i,v in y.items():
        if i[0]==j[0] and i in box and i[1]!=i[2]:
            need(v[3][0]>0,"positive matter overlap on both flanks")
            need(v[0].d[i].r[1]<0,"each flank dims")
    for k in range(3):
        f={i:z[k] for i,z in y.items()}
        need(f[j].x.r[0]>max(v.x.r[1] for i,v in f.items() if i!=j),"unique common peak")
        if k!=2:
            need(f[j].x.r[0]>0,"peak above exterior")
            need(sum(v.x.r[0] for v in f.values())>0,"normalization")
            # Twice the full inward moment, including the shell. Zero by
            # reflection at baseline. Rebuild via both orientations.
            m=sum((i[2]-i[1])*v for i,v in f.items())
            need(m.x.r[0]<=0<=m.x.r[1],"zero moment")
            for i,v in m.d.items():
                lo,hi=add(v.r,m.d[flip(i)].r)
                need(lo<=0<=hi,"moment reflection")
            negative({i:v.r for i,v in m.d.items() if i[1]<i[2]})
        for i in sorted(box):
            if i[1]>=i[2]:continue
            a,b=f[i],f[flip(i)]
            diff=a-b
            need(diff.x.r[0]<=0<=diff.x.r[1],"mirror value")
            x=folded(a.d)
            for h,v in x.items():
                lo,hi=add(v,neg(diff.d.get(h,C()).r))
                need(lo<=0<=hi,"mirror derivative")
            if k==0 and x[i][0]>0:
                need(i[0]!=j[0],"reversal on peak plane")
                exceptions.append((t,i))
                x={a:neg(v) for a,v in x.items()}
            if k==2: # raw negative density responds inward
                x={a:neg(v) for a,v in x.items()}
            negative(x)
    return j,exceptions

def main(root):
    subprocess.run([sys.executable,"-B","-S",str(Path(__file__).with_name("check_metric_transfer.py")),str(root)],check=True)
    results=[check(root,t) for t in range(-26,27)]
    ex=[i for j,x in results for i in x]
    need(ex==[(t,(x,y,z)) for t,x in [(-5,2),(1,-2)] for y,z in [(-1,0),(0,1)]],"off-peak reversals")
    print("CORE_ONSET_PASS: 53 joint peaks on axis, 106 outward moments, 159 outward contrasts per background-corrected marker on peak planes.")
    print("Off-plane inward matter contrasts:",ex)
    print("Longitudinal peak at -1 in the matched pair:",[i-26 for i,(j,_) in enumerate(results) if j[0]!=0])

if __name__=="__main__":
    main(Path(sys.argv[1]).resolve(strict=True))
