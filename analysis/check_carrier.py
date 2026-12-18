"""Stage 14v. Negative row labels denote volumes downstream of the respective planes."""
from check_aperture import read, slope, label, F
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys

def decode(path):
    vol={}
    with TemporaryDirectory() as folder:
        p=Path(folder)/'cuts'
        with open(path) as inp,p.open('w') as out:
            for line in inp:
                n,t,*v=map(int,line.split())
                if t>0:
                    out.write(line)
                    continue
                assert t in (-2,-4) and len(v)==24 and not any(v[12:])
                vals=[(F(a,2**100),F(b,2**100)) for a,b in zip(v[:12:2],v[1:12:2])]
                assert all(a<=b for a,b in vals) and vals[2][0]<=0<=vals[2][1]
                vol[n,t]=vals
        return read(p) | vol

def check(d):
    if not __debug__: raise RuntimeError("Enable assertions")
    cuts=(18,26,31,34,35,42,49,50)
    assert set(d)==({(n,t) for n in range(1,51) for t in (2,4)}
                   |{(n,-t) for n in cuts for t in (2,4)})
    # Independent checks of energy, current and forcing, both value and derivative.
    for n in cuts:
        for t in (2,4):
            v=d[n,-t]
            for k in (0,1):
                a,b=d[n,t][k]
                lo,hi=v[k]
                l,h=v[k+4]
                assert max(lo,a+l)<=min(hi,b+h)
            assert v[0][0]>0
    for n in range(2,51):
        assert all(d[n,t][0][0]>0 for t in (2,4))
        inward=(13<=n<=15 or 18<=n<=30 or 35<=n<=41 or 43<=n<=50)
        z=slope(d,n,2,4,0)
        assert (z[1]<0 if inward else z[0]>0)
    assert slope(d,50,2,4,4)[0]>0
    for x,lo,hi in [(d[50,4][0],'1.731262','1.731263'),
                    (d[50,-4][0],'0.947306','0.947307')]:
        assert F(lo)<x[0]<=x[1]<F(hi)
    for n in (18,26,30,31,34,35,42,43,49,50):
        print(n,'net response',label(slope(d,n,2,4,0)),
              'forward response',label(slope(d,n,2,4,4)))
        if n in cuts:
            for t in (2,4):
                print('plane',t,'net',label(d[n,t][0]),
                      'exchange',label(d[n,-t][4]),'stored',label(d[n,-t][0]))

def main():
    src=Path(__file__).resolve().parent
    with TemporaryDirectory() as folder:
        tmp=Path(folder)
        exe=tmp/('carrier.exe' if sys.platform=='win32' else 'carrier')
        subprocess.run(['rustc','-O','-C','overflow-checks=yes','--cfg','tail','--cfg','carrier',
                        str(src/'aperture.rs'),'-o',str(exe)],check=True)
        inp=subprocess.check_output([sys.executable,'-B',str(src/'aperture_inputs.py'),'--tail'])
        with (tmp/'out').open('wb') as out:
            subprocess.run([str(exe),'50','1'],input=inp,stdout=out,check=True)
        check(decode(tmp/'out'))

if __name__=='__main__':
    main()
