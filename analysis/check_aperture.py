"""Run the fixed-cutoff Stage 14t checks. No third-party Python or Rust packages."""
import subprocess
import tempfile
from pathlib import Path
from itertools import combinations
import sys
from fractions import Fraction as F

def read(path):
    records={}
    with open(path) as f:
        for line in f:
            n,t,*raw=map(int,line.split())
            assert len(raw)==24
            v=[(F(a,2**100),F(b,2**100)) for a,b in zip(raw[::2],raw[1::2])]
            assert all(a<=b for a,b in v)
            if t:
                for k in range(4):
                    l,h=v[k];p,q=v[k+4];a,b=v[k+8]
                    assert max(p,l+a)<=min(q,h+b)
                assert all(v[i][0]<=0<=v[i][1] for i in (2,6,10))
            records[n,t]=v
    return records

def ratio(X,Y):
    assert Y[0]>0
    choices=[x/y for x in X for y in Y]
    return min(choices),max(choices)

def rate(data,n,t,col):
    v=data[n,t]
    return ratio(v[col+3],v[col]) if v[col][0]>0 else None

def slope(data,n,u,v,col):
    a,b=rate(data,n,u,col),rate(data,n,v,col)
    if not a or not b: return None
    return (b[0]-a[1])/(v-u),(b[1]-a[0])/(v-u)


def label(x):
    if x is None:
        return 'unresolved'
    def decimal(u):
        return ('−' if u < 0 else '')+str(abs(u)//10**6)+'.'+str(abs(u)%10**6).zfill(6)
    return '['+decimal(x[0]*10**6//1)+', '+decimal(-(-x[1]*10**6//1))+']'

def sign(x):
    return '+' if x[0]>0 else '−' if x[1]<0 else '?'

def check(data):
    base,up,far=[data[k] for k in (0,1,3)]
    for m,d in data.items():
        assert len(d)==26*(7+(m==0))
        for n in range(1,27):
            # Identical source-off data up to translation and a global
            # transverse phase. Only compare detectors at equal distance.
            for i in range(2,9-2*m):
                for k in (0,4,8):
                    a,b=d[n,i][k]; c,e=base[n,i+2*m][k]
                    assert max(a,c)<=min(b,e)
    assert all(base[n,0][1][1]<0 for n in range(2,22))
    assert all(base[n,0][1][0]>0 for n in range(22,27))
    for m in (0,1):
        for n in range(18,27):
            for col in (0,4):
                assert slope(data[m],n,4-2*m,6-2*m,col)[1]<0
    assert slope(base,22,3,5,0)[0]>0
    assert slope(base,22,3,5,4) is None and base[22,3][4][1]<0
    assert slope(up,26,4,5,4)[0]>0 and slope(up,26,4,5,0)[1]<0
    assert all(far[26,i][4][1]<0 for i in range(2,9))
    # At26 in ApertureMargin.lean.
    assert up[26,2][4][0]>F('0.122') and up[26,4][4][1]<F('0.0604')
    assert up[26,2][7][0]>F('-0.00268') and up[26,4][7][1]<F('-0.00502')
    for m,d in data.items():
        print('## Launch depth',-2*m)
        for n in (22,26):
            print('\n### Update',n)
            print('\n| Plane | Net flux sign | Forward flux sign | Net center response | Forward center response |')
            print('| ---: | --- | --- | --- | --- |')
            for i in range(2,9):
                print('|',i,'|',sign(d[n,i][0]),'|',sign(d[n,i][4]),'|',
                      label(rate(d,n,i,0)),'|',label(rate(d,n,i,4)),'|')
            print('\n| Plane pair | Net secant response | Forward secant response |')
            print('| --- | --- | --- |')
            count=0
            for i,j in combinations(range(2,9),2):
                x,y=[slope(d,n,i,j,k) for k in (0,4)]
                if x or y:
                    print('|',i,'to',j,'|',label(x),'|',label(y),'|')
                    count+=1
            if not count: print('| None | unresolved | unresolved |')
            print()
    print('## Matched distances\n')
    print('| Update | Depth 0, net 4 to 6 | Forward | Depth −2, net 2 to 4 | Forward |')
    print('| ---: | --- | --- | --- | --- |')
    for n in range(18,27):
        print('|',n,'|',' | '.join(label(slope(data[m],n,4-2*m,6-2*m,k))
                                 for m in (0,1) for k in (0,4)),'|')

def main():
    if not __debug__: raise RuntimeError('Enable assertions')
    src=Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        exe=tmp/('aperture.exe' if sys.platform=='win32' else 'aperture')
        subprocess.run(['rustc','-O','-C','overflow-checks=yes',str(src/'aperture.rs'),
                        '-o',str(exe)],check=True)
        inp=subprocess.check_output([sys.executable,'-B',str(src/'aperture_inputs.py')])
        data={}
        for m in (0,1,3):
            path=tmp/str(m)
            with path.open('wb') as out:
                subprocess.run([str(exe),'26',str(m)],input=inp,stdout=out,check=True)
            data[m]=read(path)
        check(data)

if __name__=='__main__':
    main()
