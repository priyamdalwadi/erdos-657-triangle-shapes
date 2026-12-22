import RichAgreement
import TensorBalance
import TensorDense

/-!
# Balanced coordinates and a diagonal allowance for the match test
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Packing
open scoped Classical ComplexConjugate

variable {ι J : Type} {U : Finset ι} {I : Finset J} {u v : J → ι → ℂ}
  {t L R ε η : ℝ}

def stretch (t : ℝ) (u : J → ι → ℂ) (i : J) (x : ι) := (Real.sqrt t : ℂ) * u i x

theorem stretch_mass (ht : 0 < t) (U : Finset ι) (I : Finset J) (u : J → ι → ℂ) :
    mass U I (stretch t u) = t * mass U I u := by
  have e (x y : ι) : gram I (stretch t u) x y =
      ((Real.sqrt t : ℂ) ^ 2) * gram I u x y := by
    simp only [gram,stretch,map_mul,Complex.conj_ofReal,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [mass,e,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt ht.le,mul_sum]

theorem stretch_control (ht : 0 < t) (hl : t ≤ L)
    (h : Controlled U I R ε u) :
    Controlled U I (Real.sqrt L * R) (L * ε) (stretch t u) := by
  refine ⟨?_,?_⟩
  · intro i hi x hx
    rw [stretch,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (Real.sqrt_le_sqrt hl) (h.1 _ hi _ hx) (norm_nonneg _) (Real.sqrt_nonneg _)
  rw [stretch_mass ht]
  exact (mul_le_mul hl h.2 (by unfold mass; positivity) (ht.trans_le hl).le).trans_eq (by ring)

theorem stretch_tensor (ht : 0 < t) (u v : J → ι → ℂ) (i : J) (x y : ι) :
    tensor (stretch t u i) (stretch t⁻¹ v i) x y = tensor (u i) (v i) x y := by
  have h : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  simp only [tensor,stretch,Real.sqrt_inv,Complex.ofReal_inv]
  field_simp

def weight (I : Finset J) (u v : J → ι → ℂ) (x : ι) := ∑ i ∈ I, intensity u v i x

theorem stretch_weight (ht : 0 < t) (I : Finset J) (u v : J → ι → ℂ) (x : ι) :
    weight I (stretch t u) (stretch t⁻¹ v) x = scaledDiag I u v t x := by
  simp only [weight,intensity,stretch,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,Real.sq_sqrt ht.le,Real.sq_sqrt (inv_nonneg.mpr ht.le),scaledDiag]

theorem weight_le (hu : Controlled U I R ε u) (hv : Controlled U I R ε v)
    {x : ι} (hx : x ∈ U) : weight I u v x ≤ 2*R^2*I.card := by
  rw [weight,mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  rw [intensity,two_mul]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hu.1 i hi _ hx) _)
    (pow_le_pow_left₀ (norm_nonneg _) (hv.1 i hi _ hx) _)

def adjusted (I : Finset J) (u v : J → ι → ℂ) (d : ℝ) (x : ι) :=
  weight I u v x + d * I.card

def allowance (R η : ℝ) := min 1 (0.005 * η^2 / (4*R^2+1))

theorem allowance_pos (R : ℝ) (he : 0 < η) : 0 < allowance R η := by
  unfold allowance
  positivity

private theorem adjusted_gap {a b m : ℝ}
    (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ 2*R^2*m) (hb' : b ≤ 2*R^2*m)
    (he : 0 < η) :
    0.45 * ((a + allowance R η * m)*(b + allowance R η * m)) +
       0.005*η^2*m^2 ≤ 0.47*a*b+0.01*η^2*m^2 := by
  have hp := allowance_pos R he
  have hu : allowance R η ≤ 1 := min_le_left _ _
  have hu' : allowance R η * (4*R^2+1) ≤ 0.005*η^2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hh := add_le_add (add_le_add ha' hb') (mul_le_mul_of_nonneg_right hu hm)
  linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ allowance R η * m),
    mul_le_mul_of_nonneg_right hu' (sq_nonneg m),mul_nonneg ha hb,sq_nonneg (η*m)]

theorem strong_of_dense (ht : 0 < t) (he : 0 < η)
    (hu : Controlled U I R ε (stretch t u)) (hv : Controlled U I R ε (stretch t⁻¹ v))
    {x y : ι} (hp : (x,y) ∈ densePairs U I u v (scaledDiag I u v t) η) :
    Strong I (stretch t u) (stretch t⁻¹ v)
      (adjusted I (stretch t u) (stretch t⁻¹ v) (allowance R η)) (0.005*η^2) x y := by
  obtain ⟨hh,_,h⟩ := mem_filter.mp hp
  obtain ⟨hx,hy⟩ := mem_product.mp hh
  have hw (z : ι) : 0 ≤ weight I (stretch t u) (stretch t⁻¹ v) z := by
    unfold weight intensity
    positivity
  have hh := adjusted_gap (Nat.cast_nonneg I.card) (hw x) (hw y)
    (weight_le hu hv hx) (weight_le hu hv hy) he
  apply hh.trans
  simp only [stretch_weight ht,tensorSq,stretch_tensor ht]
  exact h

end Erdos657.Geometry
