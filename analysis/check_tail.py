"""External finite Taylor enclosures for the depth -2 launch and two cuts."""
from check_aperture import read, slope, label, F
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

def delta(x,y):
    return (x[0]-y[1],x[1]-y[0])

def check(d):
    if not __debug__: raise RuntimeError("Enable assertions")
    assert set(d)=={(n,t) for t in (2,4) for n in range(1,51)}
    assert d[26,2][4][0]>F('0.122') and d[26,4][4][1]<F('0.0604')
    assert d[26,2][7][0]>F('-0.00268') and d[26,4][7][1]<F('-0.00502')
    for n in range(18,35):
        assert slope(d,n,2,4,4)[1]<0
    for n in range(26,35):
        assert d[n,2][4][0]>F('0.122') and d[n,4][4][1]<F('0.0604')
    assert d[35,2][4][1]<F('-3.164')
    assert slope(d,35,2,4,4) is None
    assert d[34,2][7][0]>F('-0.002674') and d[35,2][7][1]<F('-0.10898')
    assert delta(d[35,2][7],d[34,2][7])[1]<-160*F('0.00066')
    assert all(d[n,2][4][1]<0 for n in range(35,51))
    assert all(d[n,4][4][0]>0 for n in range(26,50))
    assert d[50,2][4][1]<F('-291.029') and d[50,4][4][1]<F('-1.406')
    assert d[26,2][7][0]>F('-0.002674') and d[50,2][7][1]<F('-13.08573')
    assert delta(d[50,2][7],d[26,2][7])[1]<F('-13.083')
    assert d[49,4][7][0]>F('-0.005024') and d[50,4][7][1]<F('-0.024316')
    assert delta(d[50,4][7],d[49,4][7])[1]<-15*F('0.00125')
    for n in (26,34,35,49,50):
        for t in (2,4):
            x=d[n,t]
            print(n,t,label(x[4]),label(x[7]),label(delta(x[7],d[n-1,t][7])))
        v=slope(d,n,2,4,4)
        print('Response',label(v) if v else 'positive contrast unavailable')

def main():
    src=Path(__file__).resolve().parent
    with TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        exe=tmp/('tail.exe' if sys.platform=='win32' else 'tail')
        subprocess.run(['rustc','-O','-C','overflow-checks=yes','--cfg','tail',
                        str(src/'aperture.rs'),'-o',str(exe)],check=True)
        inp=subprocess.check_output([sys.executable,'-B',str(src/'aperture_inputs.py'),'--tail'])
        with (tmp/'out').open('wb') as out:
            subprocess.run([str(exe),'50','1'],input=inp,stdout=out,check=True)
        check(read(tmp/'out'))

if __name__=='__main__':
    main()
