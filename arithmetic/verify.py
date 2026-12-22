"""Reconstruct and check the uniform sextic theorem from a local pinned export.

Run from the maths workspace. See README.md for tooling and staging. This does
not fetch any code. All Lean files in the generated project are replaceable
copies. A changed binary is rejected before it reaches the checker.
"""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
root = here.parents[1]
work = root / "tmp" / "m08"
blob = root / "tmp" / "lean657" / "uniform" / "slice.bin"
expected = "919a318430e22fd5519bb0dc06995751d6512a524698712c192d60cbb85bfba1"
lib = Path(".lake/build/lib/lean")


def copy(src, dest, transform=lambda text: text):
    out = work / dest
    data = transform(src.read_text(encoding="utf-8")).encode("utf-8")
    if out.exists() and out.read_text(encoding="utf-8").strip() != data.decode("utf-8").strip():
        raise FileExistsError(f"Refusing to replace a different file at {out}")
    out.parent.mkdir(exist_ok=True, parents=True)
    out.write_bytes(data)


def prepare():
    for p in ("lean-toolchain", "lakefile.toml", "ReplayTerms.lean"):
        copy(here / p, p)
    for p in ("Heron", "Counting", "Shapes", "Reduction"):
        name = f"Erdos657/{p}.lean"
        copy(here.parent / "formal" / name, name)
    copy(here / "Replayed.lean", "Renewed.lean")
    copy(here / "SexticApplication.lean", "Applied.lean",
         lambda s: s.replace("import Replayed", "import Renewed"))
    copy(here / "AuditArithmetic.lean", "AuditApplied.lean",
         lambda s: s.replace("import SexticApplication", "import Applied"))


def check(log, args, required=()):
    print("+", *args, flush=True)
    with (work / log).open("wb") as out:
        result = subprocess.run(args, stdout=out, stderr=subprocess.STDOUT, cwd=work)
    trace = (work / log).read_text(encoding="utf-8", errors="replace")
    print(trace[-1250:], flush=True)
    result.check_returncode()
    if (any(word in trace.lower() for word in ("panic", "sorryax", "error:", "admit"))
            or any(word not in trace for word in required)):
        raise RuntimeError(f"Check {log} for diagnostics or missing output")


def verify():
    with blob.open("rb") as f:
        if hashlib.file_digest(f, "sha256").hexdigest() != expected:
            raise ValueError("Unexpected packed terms")
    check("support.log", ["lake", "build", "ReplayTerms:shared", "Erdos657.Reduction"])
    shared = [p for p in (work / lib.parent).iterdir()
              if p.suffix in (".dll", ".so", ".dylib") and "ReplayTerms" in p.name]
    if len(shared) != 1:
        raise RuntimeError(f"Expected one shared library, found {shared}")
    lean = ["lake", "env", "lean", "-j2", "-s65536"]
    check("clean.log", lean + [f"--load-dynlib={shared[0]}", "-o",
          str(lib / "Renewed.olean"), "Renewed.lean"], ["Kernel checked 63744 declarations"])
    check("applied.log", lean + ["-o", str(lib / "Applied.olean"), "Applied.lean"])
    check("arithmetic-audit.log", lean + ["-DwarningAsError=true", "AuditApplied.lean"],
          ["'Erdos657.Arithmetic.square_uniformity' depends on axioms:",
           "'uniform_sextic_abscissas' depends on axioms:"])
    for name in ("Applied", "Renewed"):
        check(name + "-checker.log", ["lake", "env", "leanchecker", "-v", name],
              ["replaying " + name])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("prepare", "pack", "verify"))
    action = parser.parse_args().action
    if action == "prepare":
        prepare()
    elif action == "pack":
        for script in ("index_export.py", "select_export.py", "pack_export.py"):
            subprocess.run([sys.executable, str(here / script)], check=True)
    else:
        verify()
