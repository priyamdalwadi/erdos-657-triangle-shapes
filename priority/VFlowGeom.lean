import VFlowElim

/-!
# Scaled squared distances and two real roots of each Heron quadratic
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Heron Polynomial
open scoped Classical

open Core

private theorem area_id (x o e : Point) (s : ℝ) :
    F (s*d x o) (s*d x e) (s*d e o) = 4 * (s * det (x-o) (e-o))^2 := by
  have h := heron (x-o) (e-o)
  rw [sub_sub_sub_cancel_right] at h
  change F (d x o) (d e o) (d x e) = _ at h
  unfold F at *
  linear_combination s^2 * h

theorem chord_eq (x y o e : Point) (s : ℝ) :
    (2*(s*d e o)*(s*d x y) -
      (chord (s*d x o) (s*d x e) (s*d y o) (s*d y e)).eval (s*d e o))^2 =
      (quart (s*d x o) (s*d x e) (s*d y o) (s*d y e)).eval (s*d e o) := by
  let a := s * det (x-o) (e-o)
  let b := s * det (y-o) (e-o)
  have eq : 2*(s*d e o)*(s*d x y) -
      (chord (s*d x o) (s*d x e) (s*d y o) (s*d y e)).eval (s*d e o) = -(4*a*b) := by
    simp only [chord,Polynomial.eval_sub,eval_mul,eval_add,eval_C,eval_X,a,b,Core.d,Heron.sq,det,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [eq,quart,eval_mul,eval_quad,eval_quad,area_id x o e s,area_id y o e s]
  unfold a b
  ring

def low (a b : ℝ) := a+b - 2*Real.sqrt (a*b)
def high (a b : ℝ) := a+b + 2*Real.sqrt (a*b)

theorem low_root {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (quad a b).IsRoot (low a b) := by
  rw [IsRoot.def,eval_quad,F,low]
  linear_combination -4 * Real.sq_sqrt (mul_pos ha hb).le

theorem high_root {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (quad a b).IsRoot (high a b) := by
  rw [IsRoot.def,eval_quad,F,high]
  linear_combination -4 * Real.sq_sqrt (mul_pos ha hb).le

theorem matching_roots {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : (quad c d).IsRoot (low a b)) (q : (quad c d).IsRoot (high a b)) :
    a = c ∨ a = d := by
  rw [IsRoot.def,eval_quad,F,low] at p
  rw [IsRoot.def,eval_quad,F,high] at q
  have pos : 0 < Real.sqrt (a*b) := by positivity
  have sum : a+b = c+d := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ pos.ne'
    linear_combination (p-q)/8
  have prod : a*b = c*d := by
    rw [← sum] at p
    linear_combination -p/4 - Real.sq_sqrt (mul_pos ha hb).le
  have u : (a-c)*(a-d) = 0 := by linear_combination a*sum - prod
  simpa only [mul_eq_zero,sub_eq_zero] using u

theorem distinct_root {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : a ≠ c) (hd : a ≠ d) :
    ∃ r : ℝ, (quad a b).IsRoot r ∧ ¬ (quad c d).IsRoot r := by
  by_contra! none
  exact hd ((matching_roots ha hb (none _ (low_root ha hb))
    (none _ (high_root ha hb))).resolve_left hc)

#print axioms chord_eq
#print axioms distinct_root
end Erdos657.Velocity.Flux
