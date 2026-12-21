"""Full-space harmonic certificate for brightening on both sides.
Run after check_core_split.py on the same verified archive.
"""
import sys
from pathlib import Path
from collections import defaultdict
from check_core_split import variations, certificate, nb, dirs, need

def confirm(x,c,acc):
    # Add zero rows -t (24 G(i) - sum w G(j)). All nodes are off-pole.
    check=defaultdict(int,x)
    for i,t in acc.items():
        need(max(abs(i[1]),abs(i[2]))<=5,"pole exclusion")
        check[i]-=24*t
        for d,w in dirs:
            check[nb(i,d)]+=w*t
    need(check==c,"harmonic row identity")
    need(all(max(abs(i[1]),abs(i[2]))<=6 for i in check),"exterior stencil")
    need(min(check.values())>=0 and max(check.values())>0,"strict gain")

def positive(d):
    x={i:v.r[0] for i,v in d.items()}
    c=defaultdict(int,x)
    acc=defaultdict(int)
    for _ in range(12):
        if min(c.values())>=0:break
        for i in sorted(list(c)):
            if c[i]<24 or max(abs(i[1]),abs(i[2]))>5:continue
            t=c[i]//24
            acc[i]+=t
            c[i]-=24*t
            for a,w in dirs:
                c[nb(i,a)]+=w*t
    confirm(x,c,acc)
    return x,c,acc

def check(root,t):
    control=certificate(root,t)
    j=max(control,key=lambda i:control[i][0][0])
    need(j[1:]==(0,0) and control[j][0][0]>max(v[0][1] for i,v in control.items() if i!=j),"peak")
    pair,_=variations(root,t)
    for y in [-1,0,1]:
        for z in [-1,0,1]:
            x,c,a=positive(pair((j[0],y,z))[0].d)
            if t==0 and y==-1 and z==1:
                need(len(a)>0,"test requires harmonic row")
                try:confirm(x,c,{})
                except ArithmeticError:pass
                else:raise ArithmeticError("corrupt witness accepted")
    return True

if __name__=="__main__":
    root=Path(sys.argv[1]).resolve(strict=True)
    need(all(check(root,t) for t in range(-26,27)),"incomplete gain check")
    print("CORE_GAIN_PASS: all 477 sites in the 53 central cross sections brighten. Deleted witness rejected.")
