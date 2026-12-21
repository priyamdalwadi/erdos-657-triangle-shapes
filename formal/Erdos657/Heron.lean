import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The Heron test and its common neighbors

This is the algebraic part of §2 of the main argument. To keep the argument over
the coefficient field, we use a Bézout identity for two Heron quadratics.
It exhibits the possible conflicts as roots of a third quadratic.

`UniformSquares` spells out the external uniformity hypothesis of
Chapter 1. The last bound takes it as an explicit argument.
-/

namespace Erdos657.Heron

open Polynomial

section Geometry

variable {K : Type*} [CommRing K]

/-- The Heron test in squared side lengths. -/
def F (a b t : K) : K := 4 * a * b - (a + b - t) ^ 2

/-- Squared length in Cartesian coordinates. -/
def sq (v : K × K) : K := v.1 ^ 2 + v.2 ^ 2

/-- Twice the signed area of the triangle based at the origin. -/
def det (v w : K × K) : K := v.1 * w.2 - v.2 * w.1

theorem heron (v w : K × K) :
    F (sq v) (sq w) (sq (v - w)) = 4 * det v w ^ 2 := by
  simp only [F, sq, det, Prod.fst_sub, Prod.snd_sub]
  ring

theorem isSquare_of_vectors (v w : K × K) :
    IsSquare (F (sq v) (sq w) (sq (v - w))) := by
  refine ⟨2 * det v w, ?_⟩
  rw [heron]
  ring

theorem isSquare_of_triangle (x y z : K × K) :
    IsSquare (F (sq (y - x)) (sq (z - x)) (sq (y - z))) := by
  simpa only [sub_sub_sub_cancel_right] using isSquare_of_vectors (y - x) (z - x)

end Geometry

section Orientation

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- One orientation bit suffices, even when the triangle is collinear. -/
def shape (v w : K × K) : K × K × K × Bool :=
  (sq v, sq w, sq (v - w), decide (0 ≤ det v w))

theorem det_eq_of_shape_eq {v w v' w' : K × K} (h : shape v w = shape v' w') :
    det v w = det v' w' := by
  simp only [shape, Prod.mk.injEq, decide_eq_decide] at h
  obtain ⟨ha, hb, hc, hs⟩ := h
  have hsq : det v w ^ 2 = det v' w' ^ 2 := by
    apply mul_left_cancel₀ (show (4 : K) ≠ 0 by norm_num)
    rw [← heron, ← heron, ha, hb, hc]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
  · exact he
  rw [he, neg_nonneg] at hs
  have hz : det v' w' = 0 := by
    rcases le_total (det v' w') 0 with h₀ | h₀
    · exact le_antisymm h₀ (hs.mp h₀)
    · exact le_antisymm (hs.mpr h₀) h₀
  rw [he, hz, neg_zero]

/-- Cartesian components of the complex quotient of two displacement vectors. -/
def ratio (v w : K × K) : K × K :=
  ((sq v + sq w - sq (v - w)) / (2 * sq w), -det v w / sq w)

theorem ratio_eq_of_shape_eq {v w v' w' : K × K} (h : shape v w = shape v' w') :
    ratio v w = ratio v' w' := by
  have hd := det_eq_of_shape_eq h
  simp only [shape, Prod.mk.injEq] at h
  unfold ratio
  rw [hd, h.1, h.2.1, h.2.2.1]

/-- The Cartesian ratio multiplied by the denominator vector recovers the numerator. -/
theorem ratio_mul (v w : K × K) (hw : sq w ≠ 0) :
    ((ratio v w).1 * w.1 - (ratio v w).2 * w.2,
      (ratio v w).1 * w.2 + (ratio v w).2 * w.1) = v := by
  have h : (ratio v w).1 = (v.1 * w.1 + v.2 * w.2) / sq w := by
    apply (div_eq_div_iff (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hw) hw).mpr
    simp only [sq, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [h]
  apply Prod.ext
  · simp only [ratio, div_mul_eq_mul_div, ← sub_div]
    apply (div_eq_iff hw).mpr
    unfold sq det
    ring
  · simp only [ratio, div_mul_eq_mul_div, ← add_div]
    apply (div_eq_iff hw).mpr
    unfold sq det
    ring

/-- Given a nonzero first displacement, the oriented shape determines the second. -/
theorem right_eq_of_shape_eq {v w w' : K × K} (hv : sq v ≠ 0)
    (h : shape v w = shape v w') : w = w' := by
  have hd := det_eq_of_shape_eq h
  simp only [shape, Prod.mk.injEq] at h
  have recover (z : K × K) :
      ((v.1 * (sq v + sq z - sq (v - z)) - 2 * v.2 * det v z) / (2 * sq v),
       (v.2 * (sq v + sq z - sq (v - z)) + 2 * v.1 * det v z) / (2 * sq v)) = z := by
    have hn : (2 : K) * sq v ≠ 0 := mul_ne_zero (by norm_num) hv
    apply Prod.ext <;> apply (div_eq_iff hn).mpr <;>
      simp only [sq, det, Prod.fst_sub, Prod.snd_sub] <;> ring
  have hw := recover w
  rw [hd, h.2.1, h.2.2.1, recover] at hw
  exact hw.symm

end Orientation

section Quadratics

variable {K : Type*} [Field K]

noncomputable def quad (a b : K) : K[X] := C (4 * a * b) - (C (a + b) - X) ^ 2

@[simp] theorem eval_quad (a b t : K) : (quad a b).eval t = F a b t := by
  simp [quad, F]

@[simp] theorem natDegree_quad (a b : K) : (quad a b).natDegree = 2 := by
  have h : (C (a + b) - X : K[X]).natDegree = 1 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt, natDegree_X]
    simp
  unfold quad
  rw [natDegree_sub_eq_right_of_natDegree_lt, natDegree_pow, h]
  rw [natDegree_C, natDegree_pow, h]
  decide

theorem quad_ne_zero (a b : K) : quad a b ≠ 0 := by
  intro h
  have := natDegree_quad a b
  simp [h] at this

private theorem coprime_of_combination {p q u v : K[X]} {z : K} (hz : z ≠ 0)
    (h : u * p + v * q = C z) : IsCoprime p q := by
  refine ⟨C (z⁻¹) * u, C (z⁻¹) * v, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, h, ← map_mul, inv_mul_cancel₀ hz, map_one]

/-- Eliminating the common root between two quadratics gives this constant. -/
theorem resultant_identity (a b d : K) :
    (4 * C (b - d) - (C (6 * a + 3 * b - d) - 2 * X)) * quad a b +
      (C (6 * a + 3 * b - d) - 2 * X) * quad a d = C ((b - d) * F (4 * a) b d) := by
  simp [quad, F, C_ofNat]
  ring

theorem coprime_quad {a b d : K} (h : (b - d) * F (4 * a) b d ≠ 0) :
    IsCoprime (quad a b) (quad a d) :=
  coprime_of_combination h (resultant_identity a b d)

variable [CharZero K]

/-- The two roots of each quadratic are simple when the sides are nonzero. -/
theorem separable_quad {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (quad a b).Separable := by
  have h : (8 : K) * a * b ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha) hb
  rw [separable_def]
  apply coprime_of_combination (u := 2) (v := C (a + b) - X) h
  simp [quad, derivative_pow, C_ofNat]
  ring

end Quadratics

section Conflicts

variable {K : Type*} [Field K] [DecidableEq K]

/-- Exclude a repeated choice and all possible shared roots, inside the side set. -/
noncomputable def forbidden (S : Finset K) (a b : K) : Finset K :=
  S ∩ insert b (quad (4 * a) b).roots.toFinset

theorem mem_forbidden {S : Finset K} {a b : K} (hb : b ∈ S) : b ∈ forbidden S a b := by
  simp [forbidden, hb]

theorem card_forbidden (S : Finset K) (a b : K) : (forbidden S a b).card ≤ 3 := by
  let p := quad (4 * a) b
  calc
    _ ≤ (insert b p.roots.toFinset).card := Finset.card_le_card Finset.inter_subset_right
    _ ≤ p.roots.toFinset.card + 1 := Finset.card_insert_le _ _
    _ ≤ p.roots.card + 1 := Nat.add_le_add_right (Multiset.toFinset_card_le _) _
    _ ≤ p.natDegree + 1 := Nat.add_le_add_right (card_roots' _) _
    _ = 3 := by simp [p]

theorem coprime_of_not_forbidden {S : Finset K} {a b d : K}
    (hd : d ∈ S) (hbd : d ∉ forbidden S a b) : IsCoprime (quad a b) (quad a d) := by
  apply coprime_quad
  refine mul_ne_zero (sub_ne_zero.mpr ?_) ?_
  · rintro rfl
    exact hbd (mem_forbidden hd)
  · intro h
    apply hbd
    refine Finset.mem_inter.mpr ⟨hd, Finset.mem_insert_of_mem ?_⟩
    rw [Multiset.mem_toFinset, mem_roots (quad_ne_zero _ _)]
    exact (eval_quad _ _ _).trans h

end Conflicts

section Sextic

variable {K : Type*} [Field K]

noncomputable def sextic (a b d e : K) : K[X] := quad a b * quad a d * quad a e

theorem natDegree_sextic (a b d e : K) : (sextic a b d e).natDegree = 6 := by
  unfold sextic
  rw [natDegree_mul (mul_ne_zero (quad_ne_zero _ _) (quad_ne_zero _ _)) (quad_ne_zero _ _),
    natDegree_mul (quad_ne_zero _ _) (quad_ne_zero _ _)]
  simp

/-- Common neighbors supply affine points, even at branch values. -/
theorem common_isSquare {a b d e c : K} (hb : IsSquare (F a b c))
    (hd : IsSquare (F a d c)) (he : IsSquare (F a e c)) :
    IsSquare ((sextic a b d e).eval c) := by
  simp only [sextic, eval_mul, eval_quad]
  exact (hb.mul hd).mul he

/-- The external genus-two square-value bound, stated in a finite-set form. -/
def UniformSquares (K : Type*) [Field K] (B : ℕ) : Prop :=
  ∀ p : K[X], Squarefree p → p.natDegree = 6 →
    ∀ T : Finset K, (∀ c ∈ T, IsSquare (p.eval c)) → T.card ≤ B

/-- The affine equation alone, without a smooth completion or genus assertion. -/
abbrev AffineSolutions (p : K[X]) := {z : K × K // z.2 ^ 2 = p.eval z.1}

/-- Choose a square root over each admissible abscissa. Projection is a left inverse. -/
noncomputable def liftAbscissas (p : K[X]) (T : Finset K)
    (hT : ∀ c ∈ T, IsSquare (p.eval c)) : ↥T ↪ AffineSolutions p where
  toFun c := ⟨(c.1, Classical.choose (hT c.1 c.2)), by
    rw [pow_two]
    exact (Classical.choose_spec (hT c.1 c.2)).symm⟩
  inj' := by
    intro c d h
    exact Subtype.ext (congrArg (fun z : AffineSolutions p => z.1.1) h)

/-- A uniform point count on the affine models implies the square-value hypothesis. -/
theorem uniformSquares_of_affine {B : ℕ}
    (h : ∀ p : K[X], Squarefree p → p.natDegree = 6 →
      ∃ hf : Fintype (AffineSolutions p), @Fintype.card _ hf ≤ B) :
    UniformSquares K B := by
  intro p hp hg T hT
  obtain ⟨hf, hB⟩ := h p hp hg
  simpa using (Fintype.card_le_of_embedding (liftAbscissas p T hT)).trans hB

variable [CharZero K] [DecidableEq K]

theorem squarefree_sextic {S : Finset K} {a b d e : K} (hS : ∀ x ∈ S, x ≠ 0)
    (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (hbd : d ∉ forbidden S a b) (hbe : e ∉ forbidden S a b) (hde : e ∉ forbidden S a d) :
    Squarefree (sextic a b d e) := by
  have sb := separable_quad (hS _ ha) (hS _ hb)
  have sd := separable_quad (hS _ ha) (hS _ hd)
  have se := separable_quad (hS _ ha) (hS _ he)
  have cbd := coprime_of_not_forbidden hd hbd
  have cbe := coprime_of_not_forbidden he hbe
  have cde := coprime_of_not_forbidden he hde
  exact ((sb.mul sd cbd).mul se (cbe.mul_left cde)).squarefree

/-- The common-neighbor estimate of §2, conditional only on the stated input. -/
theorem common_bound {S : Finset K} {a b d e : K} (hS : ∀ x ∈ S, x ≠ 0)
    (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (hbd : d ∉ forbidden S a b) (hbe : e ∉ forbidden S a b) (hde : e ∉ forbidden S a d)
    {B : ℕ} (hU : UniformSquares K B) (T : Finset K)
    (hT : ∀ c ∈ T, IsSquare (F a b c) ∧ IsSquare (F a d c) ∧ IsSquare (F a e c)) :
    T.card ≤ B := by
  apply hU (sextic a b d e) (squarefree_sextic hS ha hb hd he hbd hbe hde)
    (natDegree_sextic _ _ _ _) T
  intro c hc
  obtain ⟨h₁, h₂, h₃⟩ := hT c hc
  exact common_isSquare h₁ h₂ h₃

end Sextic

end Erdos657.Heron
