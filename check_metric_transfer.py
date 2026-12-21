"""Check the archived traveling-wave certificate and site/plane assumptions.

Run with python -B -S check_metric_transfer.py <path-to-Metric-research-checkout>.
The original integer inverse is in the archive's .lake/final-profile.bin.
This does not simulate an evolution or assert a Lean proof of root existence.
"""
from pathlib import Path
import subprocess
import sys

REV = "50ac8321348909bf406e0540e7e38e6355767a3f"

def main():
    root = Path(sys.argv[1]).resolve(strict=True)
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=root).strip()
    if git("rev-parse", "HEAD").decode() != REV or git("status", "--porcelain", "--", "travel", "LeanMetric"):
        raise SystemExit("Wrong or modified archive")
    travel = root / "travel"
    inv = root / ".lake" / "final-profile.bin"
    subprocess.run([sys.executable, "-B", "-S", "travel/verify.py", "--inverse", str(inv)],
                   check=True, cwd=root)
    subprocess.run([sys.executable, "-B", "-S", "travel/test_verify.py", "-v"],
                   check=True, cwd=root)
    sys.path.insert(0, str(travel))
    from equations import D, AD, AR, AI, W, M, mul, conj, square
    from geometry import sample, check
    from verify import CENTER, RADIUS
    X = [int(v) for v in CENTER.read_text(encoding="ascii").splitlines()]
    scale = D**2*AD
    check(scale % RADIUS == 0 and (M, W) == (53,477), "units")
    err = 5*(scale//RADIUS)
    # The table at x=0 runs over every time offset, hence every x as well.
    for t in range(W):
        total = 0
        for y in (-1,0,1):
            for z in (-1,0,1):
                r = sample(X,0,0,y,z,t)
                u = sample(X,1,0,y,z,t)
                up = sample(X,1,0,y,z,t+1)
                q = mul(conj(u),mul((AR,AI),up))[1]
                check(q > err and 100*6859*(q+err) < 25907*scale, "site charge")
                check(AD*square(u) > err, "nonzero transverse matter")
                check(4*361*(AD*square(r)-err) > 33**2*scale, "regulator floor")
                total += q
        check(100*6859*(total+9*err) < 25907*scale, "plane charge")
    print("METRIC_TRANSFER_SITE_CHECK_PASS: 477 offsets x 9 sites")

if __name__ == "__main__":
    main()
