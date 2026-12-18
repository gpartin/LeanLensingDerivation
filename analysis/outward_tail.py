"""Stage 14s. Enclose positive work and the first change of sign.
Run with Python 3.10+ from the repository root. No external packages.
"""
from angular_bounds import difference,table
from green_bounds import Q,one,green
from signed_response import proof,dirs,add

def verify():
    if not __debug__: raise RuntimeError('Enable assertions')
    values=table()
    G=difference(values)
    # Independent polynomial enclosure from Stage 14r, including both
    # Fourier offsets for each mirrored pair used in the calculation.
    legacy,_=green(32,radius=26)
    def checked(p):
        a,b=G(p),legacy(p)
        assert max(a.lo,b.lo)<=min(a.hi,b.hi), (p,a,b)
        return a
    for p in [(0,0,1),(1,1,2),(0,1,3),(2,-2,3)]:
        e=24*G(p)-sum(w*G(add(p,d)) for d,w in dirs.items())
        assert e.lo<=0<=e.hi
    # The normalized Green equation has a unit source at zero.
    e=24*values[0,0,0]-12*values[0,0,1]-12*values[0,1,1]
    assert e.lo<=6*Q<=e.hi
    result=proof(checked,one/2,through=22,audit_links=True)
    assert result['total_X'].hi<0
    later=result['later']
    assert all(later[i][1].hi<0 for i in range(4,22))
    assert all(later[i][0].hi<0 for i in range(4,19))
    # Match the open inequalities in FourBounds, relative to X>0.
    def between(t,x,b):
        assert t*Q<x.lo<=x.hi<b*Q, (t,x,b)
    between(-58060,later[14][1],-58059)
    between(-246803,later[18][1],-246802)
    for tick,lo in enumerate([50143,55383,136783,627946],19):
        between(lo,later[tick][0],lo+1)
    out3=sum(later[i][0] for i in range(19,22))
    out4=out3+later[22][0]
    between(242311,out3,242312)
    between(870257,out4,870258)
    between(-4492,later[21][1],-4491)
    between(623454,later[22][1],623455)
    print("Outward through 21 and 22 in early units",out3,out4)
    print("All interval and current checks passed")

if __name__=='__main__':
    verify()
