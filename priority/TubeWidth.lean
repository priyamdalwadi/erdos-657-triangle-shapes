import TubeLine

/-!
# From variance of each coordinate to uniform separation and slope
-/

noncomputable section
namespace Erdos657.Geometry.Tube
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {C N J W : ℕ}
  {S : Finset (Quad K)} {X : Plane K → ℂ} {r : ℝ}


variable {ι : Type} {T : Finset ι} {A : ι → Vec} {B d δ : ℝ} {M : ℕ}

theorem width (B : ℝ) (hb : 0 < B) :
    ∃ d : ℝ, 0 < d ∧ B*d^2 < 1 ∧ ∃ M : ℕ, B*(2*B)^2 ≤ M*(1-B*d^2) := by
  let d := Real.sqrt (1/(2*B))
  have pos : 0 < d := by unfold d; positivity
  have lt : B*d^2 < 1 := by
    rw [show d^2 = 1/(2*B) from Real.sq_sqrt (by positivity)]
    field_simp
    linarith
  obtain ⟨M,hM⟩ := exists_nat_ge (B*(2*B)^2/(1-B*d^2))
  exact ⟨d,pos,lt,M,(div_le_iff₀ (sub_pos.mpr lt)).mp hM⟩

theorem many_far (hb : 0 < B) (_hd : 0 < d) (lt : B*d^2 < 1)
    (hm : B*(2*B)^2 ≤ M*(1-B*d^2)) (box : Charts.InBox T A B) (ax : Charts.Axes T A B)
    (x : ι) (hx : x ∈ T) :
    T.card ≤ M * (T.filter fun y => d ≤ ‖(A y).1 - (A x).1‖).card := by
  let g := fun y => ‖(A y).1 - (A x).1‖
  let F := T.filter fun y => d ≤ g y
  have point (y) (hy : y ∈ T) : g y ^ 2 ≤ d^2 + if d ≤ g y then (2*B)^2 else 0 := by
    split_ifs with h
    · have u : g y ≤ 2*B := (norm_sub_le _ _).trans
        ((add_le_add (box y hy).1 (box x hx).1).trans_eq (two_mul B).symm)
      exact le_add_of_nonneg_of_le (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) u 2)
    rw [add_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge h) 2
  have cost : (T.card : ℝ) ≤ B * (T.card*d^2 + F.card*(2*B)^2) := by
    refine (ax (A x).1).1.trans (mul_le_mul_of_nonneg_left ((sum_le_sum point).trans_eq ?_) hb.le)
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have bound : (T.card : ℝ) ≤ (M:ℝ)*F.card := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr lt)
    linarith only [cost,mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) F.card)]
  exact_mod_cast bound

theorem slope (hb : 0 < B) (hd : 0 < d) (lt : B*d^2 < 1) (hδ : δ ≤ d/2)
    (hn : 0 < T.card) (box : Charts.InBox T A B) (ax : Charts.Axes T A B)
    {a b : ℂ} (thin : ∀ x ∈ T, ‖(A x).2 - a*(A x).1 - b‖ ≤ δ) :
    d / (2*B) < ‖a‖ := by
  by_contra! small
  have up := (le_div_iff₀ (by positivity : 0 < 2*B)).mp small
  have point (x) (hx : x ∈ T) : ‖(A x).2-b‖^2 ≤ d^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    have e := (norm_add_le _ _).trans (add_le_add (thin x hx)
      (show ‖a*(A x).1‖ ≤ ‖a‖*B by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (box x hx).1 (norm_nonneg _)))
    rw [show (A x).2 - a*(A x).1 - b + a*(A x).1 = (A x).2-b by ring] at e
    linarith only [e,hδ,up]
  have cost := (ax b).2.trans (mul_le_mul_of_nonneg_left (sum_le_sum point) hb.le)
  rw [sum_const,nsmul_eq_mul] at cost
  linarith only [cost,mul_lt_mul_of_pos_right lt (show (0:ℝ) < T.card by exact_mod_cast hn)]

#print axioms width
#print axioms many_far
#print axioms slope
end Erdos657.Geometry.Tube
