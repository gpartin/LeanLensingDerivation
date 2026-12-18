"""Cross-check the fixed-point operations against Python integers."""
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

def check():
    if not __debug__: raise RuntimeError('Enable assertions')
    src=Path(__file__).resolve().parent
    q=1<<160
    vals={0, 19*q, 361*q, 2**174-1, q//3, (q*355)//113}
    for n in (0,32,63,64,95,96,127,128,159,160):
        vals.update([2**n+i for i in (-1,0,1)])
    vals.update(-x for x in list(vals))
    rows=[]
    for a in sorted(vals):
        for b in sorted(vals):
            rows.append([a,b,a+b,a-b,-a,a*361,a//361,a*b//q,a>>60])
    code="""
mod wide;
use wide::{Wide,down,Q,NIL,RAW};
use std::io::{self,Read};
fn main() {
    assert_eq!(down(Q,RAW),RAW);
    assert_eq!(down(-RAW,RAW),-RAW);
    assert_eq!(down(RAW,RAW),NIL);
    let mut s=String::new();
    io::stdin().read_to_string(&mut s).unwrap();
    for line in s.lines() {
        let mut it=line.split_whitespace();
        let v:Vec<Wide>=it.by_ref().take(8).map(|x|x.parse().unwrap()).collect();
        let (a,b)=(v[0],v[1]);
        assert_eq!(&v[2..],&[a+b,a-b,-a,a*361,a.div_euclid(361),down(a,b)]);
        assert_eq!(a.emit(),it.next().unwrap().parse().unwrap());
    }
}
"""
    with TemporaryDirectory() as folder:
        p=Path(folder)
        (p/'wide.rs').write_bytes((src/'wide.rs').read_bytes())
        (p/'test.rs').write_text(code)
        subprocess.run(['rustc','-O','-C','overflow-checks=yes','test.rs'],cwd=p,check=True)
        subprocess.run([str(p/'test')],cwd=p,input=''.join(' '.join(map(str,row))+'\n' for row in rows).encode(),check=True)
    print('Wide arithmetic passed',len(rows),'integer comparisons')

if __name__=='__main__': check()
