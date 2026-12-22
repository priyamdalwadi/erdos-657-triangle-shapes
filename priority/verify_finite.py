"""Run with lake env python ../priority/verify_finite.py in erdos657/formal.

Requires a completed lake build and the hash-checked public source used by
prepare_check.py. Only the finite prefix is compiled or imported.
"""
import os
from pathlib import Path
import shutil
import subprocess

from prepare_finite import stage, WORK

HERE = Path(__file__).resolve().parent
OUT = WORK.parent / "finite-only"
MODULES = ["FiniteTools", "Progression", "MixedPrior", "EnergyBridge", "FiniteFrontier"]


def run(name, args):
    print("+", *args, flush=True)
    path = OUT / (name + ".log")
    with path.open("wb") as log:
        rc = subprocess.run(args, cwd=OUT, stdout=log, stderr=subprocess.STDOUT)
    data = path.read_text(encoding="utf-8", errors="replace")
    print(data[-1100:], flush=True)
    rc.check_returncode()
    if "sorryAx" in data or "PANIC" in data:
        raise RuntimeError(f"Rejected output in {path}")


if __name__ == "__main__":
    stage()
    OUT.mkdir(exist_ok=True)
    if (OUT / "CheckPrior.olean").exists():
        raise ValueError("Use a separate directory for the full prior result")
    paths = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    os.environ["LEAN_PATH"] = os.pathsep.join([str(OUT)] + paths)
    for module in MODULES:
        src = (WORK if module == "FiniteTools" else HERE) / (module + ".lean")
        if "import CheckPrior" in src.read_text(encoding="utf-8"):
            raise ValueError(f"Unexpected full submission import in {src}")
        shutil.copyfile(src, OUT / src.name)
        flags = [] if module == "FiniteTools" else ["-DwarningAsError=true"]
        run(module, ["lean", "-j2", "-s65536", *flags, "-o", module + ".olean", src.name])
    run("prefix-replay", ["leanchecker", "-v", *MODULES])
