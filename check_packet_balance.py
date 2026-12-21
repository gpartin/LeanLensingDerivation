"""Check the signed receiver identity without changing the production Lake graph."""
from pathlib import Path
import os, re, subprocess, sys

root = Path(__file__).resolve().parent
def check(args, cwd=root):
    return subprocess.check_output(args, cwd=cwd, text=True, encoding="utf8").strip()

def validate(path, rev):
    if check(["git","rev-parse","HEAD"], path) != rev:
        raise SystemExit(f"Unexpected dependency revision at {path}")
    if check(["git","status","--porcelain","--untracked-files=no"], path):
        raise SystemExit(f"Modified tracked files at {path}")

def main():
    maxwell = root.parent / "LeanMaxwellDerivation"
    lorentz = root.parent / "LeanLorentzInvariance"
    validate(maxwell,"880d86a25bf6af6e7746e4ba72f451f371d12b4a")
    validate(lorentz,"94c3efda9308da76dadab1518737b65802139dff")
    check([sys.executable, "check_pins.py"])
    subprocess.run(["lake", "--old", "build", "LeanDirac.FinitePeriodicTangent", "LightDeflection.LaunchEdge"], cwd=root, check=True)
    libs = [x / ".lake/build/lib/lean" for x in (maxwell,lorentz,maxwell/"Packets")]
    for lib in libs:
        if not lib.is_dir():
            raise SystemExit(f"Build the sibling provider first: {lib}")
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    path=check(["lake","env",sys.executable,"-c","import os;print(os.environ['LEAN_PATH'])"])
    env["LEAN_PATH"]=os.pathsep.join([str(x) for x in libs]+[path])
    source = root / "Checks/PacketBalance.lean"
    names = re.findall(r"^theorem (\w+)", source.read_text(encoding="utf8"), re.M)
    run = subprocess.run(["lean", str(source)], cwd=root, env=env, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, encoding="utf8")
    print(run.stdout)
    run.check_returncode()
    checked = re.findall(r"'LightDeflection.PacketBalance\.(\w+)' depends on axioms: \[([^\]]*)\]", run.stdout)
    if not names or sorted(names) != sorted(name for name, _ in checked):
        raise SystemExit("Incomplete supplement axiom report")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name, axioms in checked:
        if not set(re.split(r",\s*", axioms)) <= allowed:
            raise SystemExit(f"Unexpected dependency for {name}: {axioms}")
    print(f"Packet comparison passed for {len(names)} theorems")

if __name__=="__main__":
    main()
