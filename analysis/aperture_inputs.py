"""Prepare the interval coefficients used in the fixed-cutoff aperture proof."""
import sys
tail = sys.argv[1:] == ["--tail"]
if __name__ == "__main__" and sys.argv[1:] and not tail:
    raise SystemExit("usage: aperture_inputs.py [--tail]")
if tail:
    # Set before angular_bounds and signed_response construct any constants.
    import green_bounds
    green_bounds.Q = 1 << 192
    green_bounds.one = green_bounds.I(green_bounds.Q)
from angular_bounds import table
from signed_response import I,one,Q,Jet,C,R,K,bath,slope,rotor,depth,dirs

def export():
    if not __debug__: raise RuntimeError("Enable assertions")
    def put(x):
        assert Q == 1 << (192 if tail else 112)
        scale = 1 << (32 if tail else 12)
        print(x.lo//scale, -(-x.hi//scale))
    def complex_pair(x):
        put(x.re)
        put(x.im)
    # Same launch amplitudes, populated family and rotations as Stage 14s.
    cosine=one/2
    sine=(one-cosine**2).sqrt()
    tr=[one,cosine,2*cosine**2-one]
    symbol=sum(2*w*(1-tr[abs(depth(d))]) for d,w in dirs.items())
    delay=C(1-symbol/722,-(symbol*(1-symbol/1444)).sqrt()/19)
    put((360*one).sqrt())
    complex_pair(delay)
    complex_pair(C(tr[2],-2*cosine*sine))
    for g,lap in [(1,0),(0,1)]:
        c=Jet(R,-g)
        pop=Jet(bath,2*R*slope*g+12*lap*one/R)
        p=pop.sqrt()
        for h in [c,p,c*rotor(Jet(K)),p*rotor(c.sq()+pop)]:
            complex_pair(h.v)
            complex_pair(h.d)
    # Frequency indices, not a finite lattice or a time grid.
    bounds = (444,104,69) if tail else (256,58,38)
    for (k,a,b),x in table(*bounds).items():
        print(k,a,b,end=' ')
        put(x)

if __name__=='__main__':
    export()
