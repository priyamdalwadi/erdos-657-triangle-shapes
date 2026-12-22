import FlexNear

/-!
# Normalizing two separated coordinates

In each coordinate, take the site nearest the mean. All sites with a
different value are at least half the original separation away from
the mean. This gives a uniform bound on the normalizing multiplier.
The centered second moment is at most one, so normalization preserves
the original lower bound on each nonzero coordinate difference.
-/

noncomputable section
namespace Erdos657.Geometry.Arrays
open Finset Erdos657.Derivative Erdos657.Lower
open scoped Classical

section Scalar
variable {ι : Type*} {U : Finset ι} {f : ι → ℂ} {M : ℕ} {μ : ℝ}

theorem spread_about (hu : U.Nonempty) (hm : 0 < μ)
    (sep : ∀ x ∈ U, ∀ y ∈ U, f x ≠ f y → μ ≤ ‖f x - f y‖)
    (pop : ∀ x ∈ U, U.card ≤ (U.filter fun y => f x ≠ f y).card * M) (c : ℂ) :
    (U.card : ℝ) ≤ (M / (μ/2)^2) * ∑ y ∈ U, ‖f y - c‖ ^ 2 := by
  obtain ⟨x,hx,near⟩ := exists_min_image U (fun z => ‖f z-c‖) hu
  let V := U.filter fun y => f x ≠ f y
  have far (y : ι) (hy : y ∈ V) : (μ/2)^2 ≤ ‖f y-c‖^2 := by
    obtain ⟨hy,ne⟩ := mem_filter.mp hy
    have h := (sep x hx y hy ne).trans (norm_sub_le_norm_sub_add_norm_sub (f x) c (f y))
    rw [norm_sub_rev c (f y)] at h
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr (by linarith only [h,near y hy])
  have count : (U.card : ℝ) ≤ V.card * (M : ℝ) := by exact_mod_cast pop x hx
  have low : (V.card : ℝ) * (μ/2)^2 ≤ ∑ y ∈ U, ‖f y - c‖^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum far).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => sq_nonneg _))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right count (sq_nonneg _)).trans ?_
  rw [mul_comm _ (M : ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)

theorem lift_scalar (hu : U.Nonempty) (hm : 0 < μ) (unit : ∀ x ∈ U, ‖f x‖ ≤ 1)
    (sep : ∀ x ∈ U, ∀ y ∈ U, f x ≠ f y → μ ≤ ‖f x - f y‖)
    (pop : ∀ x ∈ U, U.card ≤ (U.filter fun y => f x ≠ f y).card * M) :
    ∃ a : ℂ, a ≠ 0 ∧ 1 ≤ ‖a‖ ∧
      (∑ y ∈ U, a * (f y - mean U f)) = 0 ∧
      (∑ y ∈ U, ‖a * (f y - mean U f)‖^2) = U.card ∧
      ∀ y ∈ U, ‖a * (f y - mean U f)‖ ≤ Real.sqrt (M / (μ/2)^2) * 2 := by
  let S := ∑ y ∈ U, ‖f y - mean U f‖^2
  let L := (M : ℝ)/(μ/2)^2
  have large : (U.card : ℝ) ≤ L * S := spread_about hu hm sep pop _
  have small : S ≤ U.card := by
    refine (centered_min U f 0).trans ?_
    simp only [sub_zero]
    have one (x) (hx : x ∈ U) : ‖f x‖^2 ≤ (1 : ℝ)^2 :=
      (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr (unit x hx)
    simpa using sum_le_sum one
  have hU : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hu)
  have hL : 0 ≤ L := by unfold L; positivity
  have hS : 0 < S := pos_of_mul_pos_right (hU.trans_le large) hL
  have hmean : ‖mean U f‖ ≤ 1 := by
    rw [mean,norm_div,Complex.norm_natCast,div_le_iff₀ hU,one_mul]
    exact (norm_sum_le U f).trans (by simpa using sum_le_sum unit)
  let a : ℂ := Real.sqrt (U.card / S : ℝ)
  have scale : ‖a‖^2 = U.card / S := by
    rw [show a = (Real.sqrt (U.card / S : ℝ) : ℂ) from rfl,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]
  have lower : 1 ≤ ‖a‖ := by
    apply (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp
    rwa [scale,one_pow,le_div_iff₀ hS,one_mul]
  have upper : ‖a‖ ≤ Real.sqrt L :=
    (Real.le_sqrt (norm_nonneg _) hL).mpr (scale.trans_le ((div_le_iff₀ hS).mpr large))
  refine ⟨a,norm_pos_iff.mp (zero_lt_one.trans_le lower),lower,?_,?_,?_⟩
  · rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
    have e : (U.card : ℂ) * mean U f = ∑ y ∈ U, f y :=
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (card_pos.mpr hu).ne')
    rw [e,sub_self,mul_zero]
  · simp_rw [norm_mul,mul_pow]
    rw [← mul_sum,scale]
    exact div_mul_cancel₀ _ hS.ne'
  intro y hy
  rw [norm_mul]
  refine mul_le_mul upper ?_ (norm_nonneg _) (Real.sqrt_nonneg _)
  exact (norm_sub_le _ _).trans ((add_le_add (unit y hy) hmean).trans_eq (by norm_num))

end Scalar

theorem lift_normalize (M : ℕ) (μ : ℝ) (hm : 0 < μ) :
    ∃ R δ : ℝ, 0 < δ ∧ ∀ K : Subfield ℝ, ∀ U : Finset (Plane K), U.Nonempty →
      ∀ Y : Plane K → Vec, (∀ x ∈ U, ‖(Y x).1‖ ≤ 1 ∧ ‖(Y x).2‖ ≤ 1) →
      (∀ x ∈ U, ∀ y ∈ U, ((Y x).1 ≠ (Y y).1 → μ ≤ ‖(Y x).1 - (Y y).1‖) ∧
        ((Y x).2 ≠ (Y y).2 → μ ≤ ‖(Y x).2 - (Y y).2‖)) →
      (∀ x ∈ U, U.card ≤ (U.filter fun y => (Y x).1 ≠ (Y y).1).card * M ∧
        U.card ≤ (U.filter fun y => (Y x).2 ≠ (Y y).2).card * M) →
      ∃ (X : Plane K → Vec) (a b : ℂ), a ≠ 0 ∧ b ≠ 0 ∧ Core.Normalized U R X ∧
        Spaced U δ X ∧ ∀ x ∈ U, ∀ y ∈ U,
          (X x).1 - (X y).1 = a*((Y x).1-(Y y).1) ∧
          (X x).2 - (X y).2 = b*((Y x).2-(Y y).2) := by
  refine ⟨Real.sqrt (M / (μ/2)^2) * 2, μ, hm, ?_⟩
  intro K U hu Y unit sep pop
  let f (x) := (Y x).1
  let g (x) := (Y x).2
  obtain ⟨a,ha,la,za,sa,ba⟩ := lift_scalar (f := f) (M := M) hu hm
    (fun x hx => (unit x hx).1) (fun x hx y hy => (sep x hx y hy).1)
    (fun x hx => (pop x hx).1)
  obtain ⟨b,hb,lb,zb,sb,bb⟩ := lift_scalar (f := g) (M := M) hu hm
    (fun x hx => (unit x hx).2) (fun x hx y hy => (sep x hx y hy).2)
    (fun x hx => (pop x hx).2)
  let X (x) : Vec := (a*(f x - mean U f), b*(g x - mean U g))
  have diff (x y) : (X x).1 - (X y).1 = a*(f x-f y) ∧
      (X x).2 - (X y).2 = b*(g x-g y) := by
    simp only [X,← mul_sub,sub_sub_sub_cancel_right,and_self]
  refine ⟨X,a,b,ha,hb,⟨za,zb,sa,sb,fun x hx => ⟨ba x hx,bb x hx⟩⟩,
    ?_,fun x _ y _ => diff x y⟩
  intro x hx y hy ne
  obtain ⟨ea,eb⟩ := diff x y
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,ea,eb,norm_mul,norm_mul]
  by_cases h : f x = f y
  · have e : g x ≠ g y := by
      intro he
      apply ne
      simp only [X,h,he]
    exact le_max_of_le_right (((sep x hx y hy).2 e).trans
      (le_mul_of_one_le_left (norm_nonneg _) lb))
  exact le_max_of_le_left (((sep x hx y hy).1 h).trans
    (le_mul_of_one_le_left (norm_nonneg _) la))

#print axioms lift_normalize

end Erdos657.Geometry.Arrays
