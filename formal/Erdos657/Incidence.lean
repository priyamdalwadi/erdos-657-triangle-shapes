import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Log

/-!
# Finite incidence statements for the mixed distance argument

The circle condition concerns the second endpoint set. The list of allowed
lengths can be arbitrary, and the two endpoint sets need not be disjoint.
-/

namespace Erdos657.Incidence

noncomputable section

open Finset

def TwoCircles : Prop :=
  ∀ (S : Finset ℂ) (c d : ℂ) (r : ℝ), c ≠ d →
    (∀ z ∈ S, ‖z - c‖ = r ∧ ‖z - d‖ = r) → S.card ≤ 2

def CircleBound (B : Finset ℂ) (b : ℕ) : Prop :=
  ∀ c : ℂ, ∀ r : ℝ, (B.filter fun x => ‖x - c‖ = r).card ≤ b

def links (A B : Finset ℂ) (r : ℝ) :=
  (A ×ˢ B).filter fun p => p.1 ≠ p.2 ∧ ‖p.1 - p.2‖ = r

def CrossedCount : Prop :=
  ∀ (A B : Finset ℂ) (D : Finset ℝ) (b N : ℕ), CircleBound B b →
    4 * A.card + (A.card + b) ≤ N → 2 * A.card * B.card ≤ N ^ 2 →
    (∑ r ∈ D, (links A B r).card ^ 2) ≤
      8134944 * (2 * A.card * B.card) * N * (Nat.log 2 (2 * A.card) + 1)

end
end Erdos657.Incidence
