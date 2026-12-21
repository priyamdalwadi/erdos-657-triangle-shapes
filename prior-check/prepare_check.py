"""Prepare an isolated proof check from a specific, already downloaded public source.
Run with Python 3 after saving the exact source in the work folder. This script does not download or run anything.
"""
from hashlib import sha256
from pathlib import Path

WORK = Path(__file__).resolve().parent / 'work'
URL = 'https://api.github.com/repos/lefttosolve2/open-math-agents/git/blobs/57ee2a7aa0c8b026be77edf00cff4bf819527c18'
SHA = '2ce8c098a9e4cb717e892c69e7edc7bc8e9d3cc0c18e66575ea18c48af840d99'

# The original first line imports a module containing a challenge placeholder.
# Give the proof only mathlib and the definitions needed by the mathematical body.
HEADER = """import Mathlib
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
set_option linter.all false
notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
noncomputable def distanceSet (A : Finset ℝ²) : Finset ℝ :=
  A.offDiag.image fun e => dist e.1 e.2
noncomputable def distinctDistances (A : Finset ℝ²) := (distanceSet A).card
def Set.IsIsoscelesFree (A : Set ℝ²) : Prop :=
  ∀ ⦃x y z : ℝ²⦄, x ∈ A → y ∈ A → z ∈ A → x ≠ y → y ≠ z → x ≠ z →
    ¬ (dist x y = dist y z ∨ dist y z = dist z x ∨ dist z x = dist x y)
"""

# The last line of the original uses type_of% to match a challenge theorem.
# Here the full target is spelled out using only ordinary distance and injectivity.
FOOTER = """
theorem check_planar :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop ∧
      ∀ n : ℕ, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n →
       (∀ x ∈ A, Set.InjOn (dist x) (↑A : Set (EuclideanSpace ℝ (Fin 2)))) →
       f n * (n : ℝ) ≤ ((A.offDiag.image fun e => dist e.1 e.2).card : ℝ) := by
  obtain ⟨f, hf, h⟩ := Nr.Cr.ke.x
  refine ⟨f, hf, ?_⟩
  intro n A hA hp
  apply h n A hA
  intro x y z hx hy hz hxy hyz hxz heq
  rcases heq with h₁ | h₂ | h₃
  · exact hxz (hp y hy hx hz ((dist_comm y x).trans h₁))
  · exact hxy (hp z hz hx hy (h₂.symm.trans (dist_comm y z)))
  · exact hyz (hp x hx hy hz (h₃.symm.trans (dist_comm z x)))
#print axioms check_planar
"""


def prepare():
    raw = (WORK / 'ThVerg-review.txt').read_bytes()
    if sha256(raw).hexdigest() != SHA:
        raise ValueError('Unexpected source. The check applies to the pinned blob only.')
    lines = raw.decode('utf-8').splitlines(keepends=True)
    assert len(lines) == 4816
    assert lines[0].strip() == 'import FormalConjectures.ErdosProblems.«657»'
    assert lines[-1].strip() == 'theorem OMA.solution : type_of% @Erdos657.erdos_657 := Nr.Cr.ke.x'
    body = ''.join(lines[1:-1])
    out = WORK / 'CheckPrior.lean'
    rendered = (HEADER + body + FOOTER).encode('utf-8')
    if out.exists() and out.read_bytes() != rendered:
        raise FileExistsError('CheckPrior.lean differs. Preserve it before creating a new copy.')
    if not out.exists():
        out.write_bytes(rendered)
    print('CheckPrior.lean', sha256(rendered).hexdigest())


if __name__ == '__main__':
    prepare()
