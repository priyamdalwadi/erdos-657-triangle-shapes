import ShellDiagonal
import ShellLocal

/-! # Energy loss when a dense subset becomes sparse -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o x y z : Plane K}
  {M N I C H J D : ℕ} {r d δ B η ε : ℝ}
  {a b τ : ℝ} {e : Plane K} {n : ℕ}
  {T : Finset (Plane K)} {A : Finset (Plane K × ℝ)} {p q : Plane K × ℝ}


def massEnergy (P U : Finset (Plane K)) (m : Plane K → ℕ) : ℝ :=
  (∑ x ∈ U, (m x : ℝ)) / (P.card:ℝ)^2

theorem energy_in_unit (U : Finset (Plane K)) (hs : U ⊆ P) {m : Plane K → ℕ}
    (le : ∀ x, m x ≤ P.card) :
    0 ≤ massEnergy P U m ∧ massEnergy P U m ≤ 1 := by
  have sum : (∑ x ∈ U, (m x : ℝ)) ≤ (P.card:ℝ)^2 := by
    refine (sum_le_sum (s := U) (fun x _ => Nat.cast_le.mpr (le x) :
      ∀ x ∈ U, (m x:ℝ) ≤ (P.card:ℝ))).trans ?_
    rw [sum_const,nsmul_eq_mul,sq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)
  unfold massEnergy
  exact ⟨by positivity,div_le_one_of_le₀ sum (by positivity)⟩

def margin (J : ℕ) : ℝ := 1/(2*((J:ℝ)+1)^2)

theorem margin_pos (J : ℕ) : 0 < margin J := by unfold margin; positivity

theorem energy_drop {m l : Plane K → ℕ} (hp : 0 < P.card)
    (hs : S ⊆ U) (hm : P.card ≤ J*S.card)
    (le : ∀ x, l x ≤ m x)
    (hi : ∀ x ∈ S, P.card ≤ J*m x)
    (lo : ∀ x ∈ S, 2*J*l x ≤ P.card) :
    margin J ≤ massEnergy P U m - massEnergy P U l := by
  let z (x) := (m x:ℝ)-(l x:ℝ)
  have nn (x) : 0 ≤ z x := sub_nonneg.mpr (Nat.cast_le.mpr (le x))
  have h (x) (hx : x ∈ S) : (P.card:ℝ) ≤ 2*((J:ℝ)+1)*z x := by
    have a : (P.card:ℝ) ≤ J*(m x:ℝ) := by exact_mod_cast hi x hx
    have b : 2*(J:ℝ)*l x ≤ P.card := by exact_mod_cast lo x hx
    have c := nn x
    unfold z at c ⊢
    linarith only [a,b,c]
  have cap : (P.card:ℝ) ≤ ((J:ℝ)+1)*S.card := by
    have a : (P.card:ℝ) ≤ J*(S.card:ℝ) := by exact_mod_cast hm
    linarith [Nat.cast_nonneg (α := ℝ) S.card]
  have key : (P.card:ℝ)^2 ≤ 2*((J:ℝ)+1)^2 * ∑ x ∈ U, z x := by
    calc
      _ ≤ (((J:ℝ)+1)*S.card)*P.card :=
        (sq _).le.trans (mul_le_mul_of_nonneg_right cap (by positivity))
      _ = ((J:ℝ)+1)*(∑ _ ∈ S, (P.card:ℝ)) := by rw [sum_const,nsmul_eq_mul,mul_assoc]
      _ ≤ ((J:ℝ)+1)*∑ x ∈ S, 2*((J:ℝ)+1)*z x :=
        mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)
      _ = 2*((J:ℝ)+1)^2 * ∑ x ∈ S, z x := by rw [← mul_sum]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
        (fun x _ _ => nn x)) (by positivity)
  unfold margin massEnergy
  rw [← sub_div,← sum_sub_distrib,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    mul_comm _ (2*((J:ℝ)+1)^2)]
  exact key

#print axioms energy_drop
end Erdos657.Geometry.Shells
