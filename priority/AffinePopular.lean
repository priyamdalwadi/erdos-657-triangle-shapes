import AffineChart

/-! # Finding popular pins in a dense relation -/

noncomputable section
namespace Erdos657.Affine
open Finset Erdos657.Core
open scoped Classical

variable {P X : Finset Point} {M : ℕ} {R : Point → Point → Prop}

def nbr (P : Finset Point) (R : Point → Point → Prop) (x : Point) :=
  P.filter (R x)

def mass (X P : Finset Point) (R : Point → Point → Prop) :=
  ∑ x ∈ X, (nbr P R x).card

theorem flip : mass X P R = mass P X (fun p x => R x p) := by
  simp only [mass,nbr,card_filter]
  rw [sum_comm]

theorem popular (h : 0 < P.card) (large : X.card*P.card ≤ M * mass X P R) :
    ∃ S ⊆ X, X.card ≤ 2*M*S.card ∧ ∀ s ∈ S, P.card ≤ 2*M*(nbr P R s).card := by
  let S := X.filter fun x => P.card ≤ 2*M*(nbr P R x).card
  refine ⟨S,filter_subset _ _,?_,fun _ hs => (mem_filter.mp hs).2⟩
  have est : 2*M*mass X P R ≤ X.card*P.card + S.card*(2*M*P.card) := by
    unfold mass
    rw [mul_sum]
    calc
      _ ≤ ∑ x ∈ X, (P.card + if P.card ≤ 2*M*(nbr P R x).card then 2*M*P.card else 0) := by
        apply sum_le_sum
        intro x _
        split
        · exact le_add_left (Nat.mul_le_mul_left _ (card_filter_le _ _))
        · omega
      _ = _ := by rw [sum_add_distrib,← sum_filter,sum_const,sum_const]; simp [S]
  have hn : X.card*P.card ≤ S.card*(2*M*P.card) := by rw [mul_assoc] at est; omega
  apply Nat.le_of_mul_le_mul_right _ h
  rwa [show 2*M*S.card*P.card=S.card*(2*M*P.card) by ring]

theorem popular_pins (hx : 0 < X.card) (good : ∀ x ∈ X, P.card ≤ 2*M*(nbr P R x).card) :
    ∃ S ⊆ P, P.card ≤ 4*M*S.card ∧
      ∀ p ∈ S, X.card ≤ 4*M*(nbr X (fun p x => R x p) p).card := by
  have h : P.card*X.card ≤ 2*M * mass P X (fun p x => R x p) := by
    rw [← flip,mass,mul_sum,mul_comm P.card]
    simpa only [sum_const,smul_eq_mul] using sum_le_sum good
  simpa only [← mul_assoc,show 2 * 2 = (4:ℕ) from rfl] using popular hx h

#print axioms popular_pins
end Erdos657.Affine
