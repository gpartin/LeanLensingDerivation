"""Check the actual local Lake overrides against the portable dependency lock."""
import json
from pathlib import Path
import subprocess


root = Path(__file__).resolve().parent
locked = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
overrides = root / ".lake" / "package-overrides.json"
local = {}
if overrides.exists():
    for entry in json.loads(overrides.read_text(encoding="utf-8"))["packages"]:
        if entry["type"] != "path":
            raise SystemExit(f"Unexpected override for {entry['name']}")
        local[entry["name"]] = root / entry["dir"]
unknown = local.keys() - {p["name"] for p in locked}
if unknown:
    raise SystemExit(f"Unlisted dependencies {unknown}")


def git(path, *args):
    return subprocess.check_output(["git", "-C", str(path), *args], text=True).strip()


for package in locked:
    name = package["name"]
    path = local.get(name, root / ".lake" / "packages" / name)
    revision = git(path, "rev-parse", "HEAD")
    if revision != package["rev"]:
        raise SystemExit(f"{name} is at {revision} instead of {package['rev']}")
    if git(path, "status", "--porcelain", "--untracked-files=no"):
        raise SystemExit(f"{name} has tracked modifications")
    print(name, revision)
print(f"Verified {len(locked)} Git revisions and tracked files")
