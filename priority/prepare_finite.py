"""Select only the finite estimates in the first half of the prior source.

The output is generated locally and is not distributed. It contains neither
the prior solution nor the concluding finite-scale argument.
"""
from hashlib import sha256
from prepare_check import prepare, WORK

def stage():
    prepare()
    lines = (WORK/'CheckPrior.lean').read_text(encoding='utf-8').splitlines()
    assert lines[2348] == "end Cr"
    assert lines[2349] == "open Cr.PR Cr.Hr"
    code = "\n".join(lines[:2349]) + """
end Nr
end
#print axioms Nr.Cr.Vn.iU
#print axioms Nr.Cr.HK.pR
#print axioms Nr.Cr.HK.sR
#print axioms Nr.Cr.Cs.Rt
"""
    assert "lemma x:∃f:ℕ->ℝ" not in code
    blob = code.encode("utf-8")
    dest = WORK/'FiniteTools.lean'
    if dest.exists() and dest.read_bytes() != blob:
        raise ValueError("FiniteTools.lean already exists with different contents")
    dest.write_bytes(blob)
    print(dest.name, sha256(blob).hexdigest())

if __name__ == "__main__":
    stage()
