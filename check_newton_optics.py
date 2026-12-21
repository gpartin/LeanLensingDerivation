"""Check the optical application against two exact local Newton sources.

Run after verify.py --old. No Newton checkout or Lake dependency is changed.
"""
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parent
newton = root.parent / "LeanNewtonDerivation"
pin = "67c9bc4b4597ee916459d38b4c2ce861e90a985e"
hashes = {
    "Gradient": "55cad83f1ebc78336c2b4b08eef5a42d747d18e27acbf6123931116a2bb05db3",
    "Adjacent": "a29d51ba21bdb290e8fdf9dda735fe2991458bb4183e574aea91f79d8bd7c3e0",
}
subprocess.run(["git", "-C", str(newton), "cat-file", "-e", pin + "^{commit}"], check=True)
with tempfile.TemporaryDirectory(dir=root / ".lake") as tmp:
    src = Path(tmp) / "LeanNewtonDerivation"
    src.mkdir()
    env = dict(os.environ, LEAN_PATH=tmp, LEAN_NUM_THREADS="1")
    lean = ["lake", "--old", "env", "lean", "-j1"]
    for mod, sha in hashes.items():
        f = src / (mod + ".lean")
        data = (newton / "LeanNewtonDerivation" / f.name).read_bytes()
        if hashlib.sha256(data).hexdigest() != sha:
            raise SystemExit("Review changed Newton source before repinning " + mod)
        f.write_bytes(data)
        subprocess.run(lean + ["-R", tmp, "-o", str(f.with_suffix(".olean")), str(f)],
                       cwd=root, env=env, check=True)
    result = subprocess.run(lean + ["Companion/NewtonOptics.lean"], cwd=root,
                            env=env, capture_output=True, text=True, encoding="utf-8")
    print(result.stdout, result.stderr)
    result.check_returncode()
    if "sorryAx" in result.stdout or "opticalLimit' depends on axioms" not in result.stdout:
        raise SystemExit("Incomplete companion audit")
    print("NEWTON_OPTICS_PASS")
