"""Produce a harmonic witness by a sine transform. Only the independent
integer inequalities in confirm() certify the result. Not a time evolution."""
from check_mixed_charge import weights,dirs,Path,sys,Z,need
import numpy as np
from scipy.fft import dstn

R=48
UNIT=10**18

def grid(x,R):
    a=np.zeros((2*R+1,)*3,dtype=np.int64)
    for (i,j,k),v in x.items():
        need(max(abs(i),abs(j),abs(k))<=R and j<k,"domain")
        n=(v[0]*UNIT)//Z
        need(abs(n)<UNIT,"coefficient range")
        a[i+R,j+R,k+R]=n
        a[i+R,k+R,j+R]=-n
    return a

def witness(x):
    target=grid(x,R)
    N=2*R+1
    g=np.arange(1,N+1)*np.pi/(N+1)
    a=np.cos(g)[:,None,None]
    b=np.cos(g)[None,:,None]
    c=np.cos(g)[None,None,:]
    L=24-4*(a+b+c+a*b+b*c+c*a)
    def sine(X):return dstn(X,1,norm="ortho")
    rhs=target.astype(float)-512*np.sign(np.arange(N)[None,:]-np.arange(N)[:,None])
    t=sine(sine(rhs)/L)
    t=np.triu(np.rint(t).astype(np.int64),1)
    return t-t.swapaxes(1,2)

def confirm(x,t):
    # Exact residual in the reflected cube and on its complete shell.
    # 48*10^17 + 10^18 < 2^63. No overflow or floating point in the test.
    need(t.shape==(2*R+1,)*3 and t.dtype==np.int64,"array")
    need(int(t.min())>=-10**17 and int(t.max())<=10**17,"witness range")
    need(np.array_equal(t,-t.swapaxes(1,2)),"antisymmetry")
    f=grid(x,R+1)
    f[1:-1,1:-1,1:-1]-=24*t
    for d,w in dirs:
        f[tuple(slice(1+a,2*R+2+a) for a in d)]+=w*t
    need(np.array_equal(f,-f.swapaxes(1,2)),"harmonic identity")
    lo=int(np.triu(f,1).min())
    need(lo>=0 and int(np.triu(f,1).max())>0,"lower bound "+str(lo))
def mix(x,y,p,q):
    def mul(v,n):
        a,b=v
        return (n*a,n*b) if n>0 else (n*b,n*a)
    return {i:tuple(a+b for a,b in zip(mul(x.get(i,(0,0)),p),mul(y.get(i,(0,0)),q))) for i in set(x)|set(y)}

def test(a,b,damage=False):
    for p,q in [(200,1),(-16,-1)]:
        # Divide by a positive integer before forming outward rounded bounds.
        x={i:(l//200,-(-h//200)) for i,(l,h) in mix(a,b,p,q).items()}
        t=witness(x)
        confirm(x,t)
        if damage:
            bad=t.copy()
            bad[R,R-1,R+1]+=UNIT//100
            bad[R,R+1,R-1]-=UNIT//100
            try:confirm(x,bad)
            except ArithmeticError:pass
            else:raise ArithmeticError("altered symmetric witness accepted")

if __name__=="__main__":
    root=Path(sys.argv[1]).resolve(strict=True)
    # Run check_mixed_charge.py first to validate the input archive.
    for t in range(-26,27):
        test(*weights(root,t),damage=t==0)
        if t%5==0:print("checked through",t,flush=True)
    print("CHARGE_TURN_PASS: 53 starts, B >= 50, 1/200 < inward return / outward loss < 1/16")
