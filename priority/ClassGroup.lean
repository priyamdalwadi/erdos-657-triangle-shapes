import ClassTests
import ClassPacking

/-!
# Exact membership patterns inside one approximate triple
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} {P T : Finset (Plane K)} {C J L : ℕ}

variable {S A : Finset (Plane K)} {M : ℕ} {u : Trio K}

def testCost (C M : ℕ) := 4*(C^3)*(M^3)^2

def Cuts (S : Finset (Plane K)) (J : ℕ) (u : Trio K) (A : Finset (Plane K)) : Prop :=
  A ⊆ S ∧ ∀ x ∈ A, ∀ y ∈ S, y ∉ A →
    ∃ U ∈ [u.1,u.2.1,u.2.2].toFinset, (rowSet U x ∩ rowSet U y).card*J ≤ S.card

def members (S : Finset (Plane K)) (C M : ℕ) (u : Trio K) :=
  S.powerset.filter fun A => Large S M u ∧ Cuts S (testCost C M) u A

theorem members_bound (hp : Proper P) (sub : S ⊆ P) (hn : 0 < S.card)
    (hd : (allLabels P).card ≤ C*S.card) (hm : 0 < M) (u : Trio K) :
    (members S C M u).card ≤ 2^(2*(C^3)*(M^3)) := by
  by_cases good : Large S M u
  · let D := allLabels P
    have count : (D ×ˢ D ×ˢ D).card ≤ C^3*S.card^3 := by
      simp only [card_product]
      rw [← mul_pow,show D.card*(D.card*D.card) = D.card^3 by ring]
      exact Nat.pow_le_pow_left hd _
    apply class_packing S _ _ (trial u) (by positivity) (by positivity) count
    · exact fun _ ha => (mem_filter.mp ha).2.2.1
    · exact fun _ hx => trial_size good hp sub hx
    exact fun _ ha _ hx _ hy no =>
      trial_inter good ((mem_filter.mp ha).2.2.2 _ hx _ hy no)
  have empty : members S C M u = ∅ := by simp [members,good]
  rw [empty,card_empty]
  exact Nat.zero_le _

def setsOf (S : Finset (Plane K)) (C M : ℕ) (I : Finset (Finset (Plane K))) :=
  (I ×ˢ I ×ˢ I).biUnion (members S C M)

theorem setsOf_bound (hp : Proper P) (sub : S ⊆ P) (hn : 0 < S.card)
    (hd : (allLabels P).card ≤ C*S.card) (hm : 0 < M) {I : Finset (Finset (Plane K))}
    {N : ℕ} (h : I.card ≤ N) :
    (setsOf S C M I).card ≤ N^3*2^(2*(C^3)*(M^3)) := by
  refine card_biUnion_le.trans ((sum_le_sum fun t _ => members_bound hp sub hn hd hm t).trans ?_)
  rw [sum_const,smul_eq_mul,card_product,card_product,
    show I.card*(I.card*I.card) = I.card^3 by ring]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)

#print axioms setsOf_bound
end Erdos657.Lower.LocalSites
