import Erdos657.Packing

/-!
# Squared Gram sums for tensors of residual columns

Reversing the order of summation transfers the energy of a mixed Gram
matrix to a scalar product of two ordinary Gram matrices. For tensors
of functions in two slots these latter matrices factor entrywise.
-/
noncomputable section
namespace Erdos657.Packing
open Finset
open scoped Classical ComplexConjugate

variable {ι κ J : Type*} {U : Finset ι} {V : Finset κ} {I : Finset J}
  {u : J → ι → ℂ} {v : J → κ → ℂ} {R : ℝ}

def crossGram (I : Finset J) (u : J → ι → ℂ) (v : J → κ → ℂ) (x : ι) (y : κ) : ℂ :=
  ∑ i ∈ I, u i x * conj (v i y)

private theorem re_square (z : ℂ) : (z * conj z).re = ‖z‖^2 := by
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]

private theorem expand_cross (x : ι) (y : κ) :
    ‖crossGram I u v x y‖^2 =
      ∑ i ∈ I, ∑ j ∈ I, (u i x * conj (u j x) * conj (v i y * conj (v j y))).re := by
  rw [← re_square,crossGram,map_sum,sum_mul,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [map_mul,starRingEnd_self_apply]
  congr 1
  ring

private theorem expand_dual (i j : J) :
    (gram U (fun x k => u k x) i j * conj (gram V (fun y k => v k y) i j)).re =
      ∑ x ∈ U, ∑ y ∈ V, (u i x * conj (u j x) * conj (v i y * conj (v j y))).re := by
  rw [gram,gram,map_sum,sum_mul,Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum,Complex.re_sum]

theorem crossGram_identity (U : Finset ι) (V : Finset κ) (I : Finset J)
    (u : J → ι → ℂ) (v : J → κ → ℂ) :
    (∑ x ∈ U, ∑ y ∈ V, ‖crossGram I u v x y‖^2) =
      ∑ i ∈ I, ∑ j ∈ I,
        (gram U (fun x k => u k x) i j * conj (gram V (fun y k => v k y) i j)).re := by
  simp only [expand_cross,expand_dual,← sum_product' U V,← sum_product' I I]
  rw [sum_comm]

theorem gram_sq_flip (U : Finset ι) (I : Finset J) (u : J → ι → ℂ) :
    (∑ x ∈ U, ∑ y ∈ U, ‖gram I u x y‖^2) =
      ∑ i ∈ I, ∑ j ∈ I, ‖gram U (fun x k => u k x) i j‖^2 := by
  simpa only [re_square,crossGram,gram] using crossGram_identity U U I u u

theorem crossGram_cauchy (U : Finset ι) (V : Finset κ) (I : Finset J)
    (u : J → ι → ℂ) (v : J → κ → ℂ) :
    (∑ x ∈ U, ∑ y ∈ V, ‖crossGram I u v x y‖^2)^2 ≤
      (∑ x ∈ U, ∑ y ∈ U, ‖gram I u x y‖^2) *
      (∑ x ∈ V, ∑ y ∈ V, ‖gram I v x y‖^2) := by
  have cs := sum_mul_sq_le_sq_mul_sq (I ×ˢ I)
    (fun p => ‖gram U (fun x i => u i x) p.1 p.2‖)
    (fun p => ‖gram V (fun x i => v i x) p.1 p.2‖)
  simp only [sum_product] at cs
  rw [gram_sq_flip U,gram_sq_flip V]
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 2) cs
  rw [crossGram_identity]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul,Complex.norm_conj])

theorem gram_entry_bound (hu : ∀ i ∈ I, ∀ x ∈ U, ‖u i x‖ ≤ R)
    {x y : ι} (hx : x ∈ U) (hy : y ∈ U) :
    ‖gram I u x y‖ ≤ I.card * R^2 := by
  unfold gram
  rw [← nsmul_eq_mul,← sum_const]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_mul,Complex.norm_conj,sq]
  exact mul_le_mul (hu i hi x hx) (hu i hi y hy) (norm_nonneg _)
    ((norm_nonneg _).trans (hu i hi x hx))

theorem gram_sq_bound (hu : ∀ i ∈ I, ∀ x ∈ U, ‖u i x‖ ≤ R) :
    (∑ x ∈ U, ∑ y ∈ U, ‖gram I u x y‖^2) ≤ I.card * R^2 * mass U I u := by
  rw [mass,mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [mul_sum]
  refine sum_le_sum fun y hy => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (gram_entry_bound hu hx hy) (norm_nonneg _)

def pairColumn (u : J → ι → ℂ) (v : J → κ → ℂ) (i : J) (p : ι × κ) :=
  u i p.1 * v i p.2

theorem pairColumn_gram (U : Finset ι) (V : Finset κ)
    (u : J → ι → ℂ) (v : J → κ → ℂ) (i j : J) :
    gram (U ×ˢ V) (fun p k => pairColumn u v k p) i j =
      gram U (fun x k => u k x) i j * gram V (fun y k => v k y) i j := by
  unfold gram
  rw [sum_product,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [pairColumn,map_mul]
  ring

/-- The first coordinate supplies cancellation. The second only has to be bounded. -/
theorem pairColumn_mass (hu : ∀ i ∈ I, ∀ x ∈ U, ‖u i x‖ ≤ R)
    (hv : ∀ i ∈ I, ∀ y ∈ V, ‖v i y‖ ≤ R) :
    (∑ p ∈ U ×ˢ V, ∑ q ∈ U ×ˢ V, ‖gram I (pairColumn u v) p q‖^2) ≤
      (V.card : ℝ)^2 * R^4 * I.card * R^2 * mass U I u := by
  have hv' : ∀ y ∈ V, ∀ i ∈ I, ‖(fun y i => v i y) y i‖ ≤ R := fun y hy i hi => hv i hi y hy
  have hb : (∑ p ∈ U ×ˢ V, ∑ q ∈ U ×ˢ V, ‖gram I (pairColumn u v) p q‖^2) ≤
      (V.card * R^2)^2 * (∑ x ∈ U, ∑ y ∈ U, ‖gram I u x y‖^2) := by
    rw [gram_sq_flip,gram_sq_flip U,mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [pairColumn_gram,norm_mul,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (gram_entry_bound hv' hi hj) _) (sq_nonneg _)
  exact hb.trans ((mul_le_mul_of_nonneg_left (gram_sq_bound hu) (sq_nonneg _)).trans_eq (by ring))

theorem pairColumn_cross {u' : J → ι → ℂ} {v' : J → κ → ℂ}
    (hu : ∀ i ∈ I, ∀ x ∈ U, ‖u i x‖ ≤ R)
    (hv : ∀ i ∈ I, ∀ y ∈ V, ‖v i y‖ ≤ R)
    (hu' : ∀ i ∈ I, ∀ x ∈ U, ‖u' i x‖ ≤ R)
    (hv' : ∀ i ∈ I, ∀ y ∈ V, ‖v' i y‖ ≤ R) :
    (∑ p ∈ U ×ˢ V, ∑ q ∈ U ×ˢ V,
      ‖crossGram I (pairColumn u v) (pairColumn u' v') p q‖^2)^2 ≤
      ((V.card : ℝ)^2 * R^4 * I.card * R^2)^2 * mass U I u * mass U I u' := by
  refine (crossGram_cauchy _ _ _ _ _).trans ?_
  refine (mul_le_mul (pairColumn_mass hu hv) (pairColumn_mass hu' hv')
    (by positivity) (by unfold mass; positivity)).trans_eq ?_
  ring

#print axioms gram_sq_flip
#print axioms crossGram_cauchy
#print axioms pairColumn_mass
#print axioms pairColumn_cross

theorem pairColumn_uniform {u' : J → ι → ℂ} {v' : J → κ → ℂ} {ε : ℝ} (he : 0 ≤ ε)
    (hu : ∀ i ∈ I, ∀ x ∈ U, ‖u i x‖ ≤ R)
    (hv : ∀ i ∈ I, ∀ y ∈ V, ‖v i y‖ ≤ R)
    (hu' : ∀ i ∈ I, ∀ x ∈ U, ‖u' i x‖ ≤ R)
    (hv' : ∀ i ∈ I, ∀ y ∈ V, ‖v' i y‖ ≤ R)
    (hm : mass U I u ≤ ε * I.card * (U.card : ℝ)^2)
    (hm' : mass U I u' ≤ ε * I.card * (U.card : ℝ)^2) :
    (∑ p ∈ U ×ˢ V, ∑ q ∈ U ×ˢ V,
      ‖crossGram I (pairColumn u v) (pairColumn u' v') p q‖^2) ≤
      ε * R^6 * (I.card : ℝ)^2 * ((U ×ˢ V).card : ℝ)^2 := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (pairColumn_cross hu hv hu' hv').trans ?_
  rw [mul_assoc _ (mass _ _ _) (mass _ _ _),card_product,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hm hm' (by unfold mass; positivity) (by positivity))
    (sq_nonneg _)).trans_eq ?_
  ring

theorem gram_conjugate (I : Finset J) (u : J → ι → ℂ) (x y : ι) :
    gram I (fun i z => conj (u i z)) x y = conj (gram I u x y) := by
  simp only [gram,map_sum,map_mul]

theorem mass_conjugate (U : Finset ι) (I : Finset J) (u : J → ι → ℂ) :
    mass U I (fun i x => conj (u i x)) = mass U I u := by
  simp only [mass,gram_conjugate,Complex.norm_conj]

#print axioms pairColumn_uniform
#print axioms mass_conjugate

end Erdos657.Packing
