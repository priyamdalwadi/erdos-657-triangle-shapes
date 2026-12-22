import VFlowPins

/-!
# Two distinct pins with a positive fraction of common neighbors
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset
open scoped Classical

theorem two_pins {ι : Type} (P : Finset ι) (A : ι → ι → Prop) {k : ℕ}
    (hn : 2*k^2 < P.card)
    (h : P.card^2 ≤ k * (∑ i ∈ P, (P.filter fun x => A i x).card)) :
    ∃ x ∈ P, ∃ y ∈ P, y ≠ x ∧
      P.card ≤ (2*k^2)*(P.filter fun i => A i x ∧ A i y).card := by
  let n := P.card
  have pos : 0 < n := Nat.zero_le _ |>.trans_lt hn
  let r (i) := (P.filter fun x => A i x).card
  let f (x y) := (P.filter fun i => A i x ∧ A i y).card
  have count : ∑ x ∈ P, ∑ y ∈ P, f x y = ∑ i ∈ P, r i ^ 2 := by
    simp only [f,r,card_filter,pow_two,sum_mul,mul_sum]
    conv_lhs =>
      arg 2
      ext x
      rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases u : A i x <;> by_cases v : A i y <;> simp [u,v]
  have lower : n^3 ≤ k^2 * ∑ i ∈ P, r i ^ 2 := by
    have cs := sum_mul_sq_le_sq_mul_sq P (fun _ => (1:ℕ)) r
    simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at cs
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      n*n^3 = (n^2)^2 := by ring
      _ ≤ (k*(∑ i ∈ P, r i))^2 := Nat.pow_le_pow_left h _
      _ = k^2*(∑ i ∈ P, r i)^2 := mul_pow _ _ _
      _ ≤ k^2*(n*∑ i ∈ P, r i^2) := Nat.mul_le_mul_left _ cs
      _ = _ := by ring
  by_contra! small
  have row (x) (hx : x ∈ P) :
      2*k^2*(∑ y ∈ P, f x y) ≤ n*n+2*k^2*n := by
    rw [mul_sum]
    calc
      _ ≤ ∑ y ∈ P, (n + if x = y then 2*k^2*n else 0) := by
        apply sum_le_sum
        intro y hy
        by_cases hxy : x = y
        · rw [ite_eq_left hxy]
          exact (Nat.mul_le_mul_left _ (card_filter_le _ _)).trans (Nat.le_add_left _ _)
        rw [ite_eq_right hxy,add_zero]
        exact (small x hx y hy (Ne.symm hxy)).le
      _ = _ := by rw [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq,ite_eq_left hx]
  have upper := sum_le_sum row
  rw [← mul_sum,count,sum_const,smul_eq_mul] at upper
  have bad : 2*k^2*(∑ i ∈ P, r i^2) < 2*n^3 := by
    refine upper.trans_lt ?_
    change n*(n*n+2*k^2*n) < 2*n^3
    have strict := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hn pos) pos
    change n*(2*k^2*n) < n*(n*n) at strict
    linarith only [strict]
  rw [mul_assoc] at bad
  exact (not_le_of_gt bad) (Nat.mul_le_mul_left _ lower)

#print axioms two_pins
end Erdos657.Velocity.Flux
