import VFlowPins

/-!
# A bounded-degree elimination for a pair of pins

The pins need not have a known mutual distance. Two representations of
one further squared length give a polynomial in that mutual distance.
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Heron Polynomial
open scoped Classical


variable {K : Type} [Field K]

def chord (a b c d : K) : K[X] :=
  C (2*(a+c)) * X - (X + C (a-b))*(X + C (c-d))

def quart (a b c d : K) : K[X] := quad a b * quad c d

def eliminate (a b c d e f g h : K) : K[X] :=
  let L := chord a b c d - chord e f g h
  let H := quart a b c d
  let J := quart e f g h
  (J - H - L^2)^2 - (2 * L)^2 * H

theorem elim_degree (a b c d e f g h : K) :
    (eliminate a b c d e f g h).natDegree ≤ 8 := by
  have c₂ (a b c d : K) : (chord a b c d).natDegree ≤ 2 := by
    unfold chord
    apply (natDegree_sub_le _ _).trans
    exact max_le (natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X]; decide))
      (natDegree_mul_le.trans (by rw [natDegree_X_add_C,natDegree_X_add_C]))
  have l := natDegree_sub_le_of_le (c₂ a b c d) (c₂ e f g h)
  have m : ((chord a b c d - chord e f g h)^2).natDegree ≤ 4 := by
    rw [natDegree_pow]; exact Nat.mul_le_mul_left 2 l
  have q₄ (a b c d : K) : (quart a b c d).natDegree ≤ 4 :=
    natDegree_mul_le.trans (by simp)
  have left := natDegree_sub_le_of_le (natDegree_sub_le_of_le (q₄ e f g h) (q₄ a b c d)) m
  have right : (2 * (chord a b c d - chord e f g h)).natDegree ≤ 2 :=
    natDegree_mul_le.trans (by simpa using l)
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · rw [natDegree_pow]; exact Nat.mul_le_mul_left 2 left
  · exact natDegree_mul_le_of_le (show ((2 * (chord a b c d - chord e f g h))^2).natDegree ≤ 4 by
      rw [natDegree_pow]; exact Nat.mul_le_mul_left 2 right) (q₄ a b c d)

theorem map_elim {L : Type} [Field L] (σ : K →+* L) (a b c d e f g h : K) :
    (eliminate a b c d e f g h).map σ =
    eliminate (σ a) (σ b) (σ c) (σ d) (σ e) (σ f) (σ g) (σ h) := by
  simp [eliminate,chord,quart,quad,map_ofNat]

theorem elim_root {a b c d e f g h t w : K}
    (p : (w - (chord a b c d).eval t)^2 = (quart a b c d).eval t)
    (q : (w - (chord e f g h).eval t)^2 = (quart e f g h).eval t) :
    (eliminate a b c d e f g h).eval t = 0 := by
  simp only [eliminate,Polynomial.eval_sub,eval_mul,eval_pow,eval_ofNat,← p,← q]
  ring

private theorem parity {k l : ℝ[X]} {a b c d r : ℝ}
    (root : (quad a b).IsRoot r) (miss : ¬ (quad c d).IsRoot r)
    (ha : a ≠ 0) (hb : b ≠ 0) (e : k^2 = l^2 * quart a b c d) : l = 0 := by
  by_contra hl
  have hp := quad_ne_zero a b
  have hq := quad_ne_zero c d
  have hm := (rootMultiplicity_pos hp).mpr root
  have hn := rootMultiplicity_le_one_of_separable (separable_quad ha hb) r
  have nz := mul_ne_zero (mul_ne_zero hl hl) (mul_ne_zero hp hq)
  rw [pow_two,pow_two,quart] at e
  have e' := congrArg (rootMultiplicity r) e
  rw [rootMultiplicity_mul (e.symm ▸ nz : k*k ≠ 0),rootMultiplicity_mul nz,
    rootMultiplicity_mul (mul_ne_zero hl hl),rootMultiplicity_mul (mul_ne_zero hp hq),
    rootMultiplicity_eq_zero miss] at e'
  omega

theorem quart_of_zero {a b c d e f g h r : ℝ}
    (root : (quad a b).IsRoot r) (miss : ¬ (quad c d).IsRoot r)
    (ha : a ≠ 0) (hb : b ≠ 0) (zero : eliminate a b c d e f g h = 0) :
    quart a b c d = quart e f g h := by
  unfold eliminate at zero
  dsimp only at zero
  have u := parity root miss ha hb (sub_eq_zero.mp zero)
  have s := (mul_eq_zero.mp u).resolve_left (by norm_num)
  rw [s] at zero
  simpa using (sub_eq_zero.mp (show quart e f g h - quart a b c d = 0 by simpa using zero)).symm

#print axioms quart_of_zero
#print axioms elim_degree
end Erdos657.Velocity.Flux
