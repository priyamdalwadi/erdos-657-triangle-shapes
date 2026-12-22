import Erdos657.PackingLength
import Erdos657.PackingTensor

/-!
# A one-coordinate test for variation in a normalized family

The estimate separates the part controlled by labels from the part
controlled by the interaction of the two residual coordinates.
-/
namespace Erdos657.Packing
open Finset Derivative
open scoped Classical ComplexConjugate
noncomputable section
variable {ι J : Type*}

def dot (U : Finset ι) (f g : ι → ℂ) := ∑ x ∈ U, f x * conj (g x)

def prodGap (A B : ι → ℂ) (x y : ι) := (A x - A y) * (B x - B y)

theorem dot_self (U : Finset ι) (u : ι → ℂ) :
    dot U u u = ((∑ x ∈ U, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
  simp [dot, Complex.mul_conj, Complex.sq_norm]

theorem dot_flip (U : Finset ι) (u v : ι → ℂ) :
    dot U v u = conj (dot U u v) := by
  simp [dot,mul_comm]

theorem dot_add (U : Finset ι) (u v w : ι → ℂ) :
    dot U u (v + w) = dot U u v + dot U u w := by
  simp [dot,mul_add,sum_add_distrib]

theorem dot_add_left (U : Finset ι) (u v w : ι → ℂ) :
    dot U (u + v) w = dot U u w + dot U v w := by
  simp [dot,add_mul,sum_add_distrib]

theorem dot_zero (U : Finset ι) (I : Finset J) (a : J → ι → ℂ) (m : ι → ℂ) :
    ∑ i ∈ I, dot U (noise I a i) m = 0 := by
  unfold dot
  rw [sum_comm]
  simp_rw [← sum_mul, noise_sum, zero_mul, sum_const_zero]

theorem dot_bound {U : Finset ι} (f : ι → ℂ) {g : ι → ℂ} {R : ℝ}
    (hg : ∀ x ∈ U, ‖g x‖ ≤ R) : ‖dot U f g‖ ≤ size U f * R := by
  unfold dot size
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x hx => ?_)
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_left (hg x hx) (norm_nonneg _)

theorem bil_identity {U : Finset ι} (A B u : ι → ℂ)
    (hu : ∑ x ∈ U, u x = 0) (hb : ∑ y ∈ U, B y = 0) :
    bil U u B (prodGap A B) =
      -(dot U u A * dot U B B) - dot U u B * dot U B A := by
  have e (x y : ι) : u x * B y * conj (prodGap A B x y) =
      (u x * conj (A x * B x)) * B y + u x * (B y * conj (A y * B y)) -
      (u x * conj (A x)) * (B y * conj (B y)) -
      (u x * conj (B x)) * (B y * conj (A y)) := by
    simp only [prodGap,map_mul,map_sub]
    ring
  unfold bil dot
  simp only [e,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,hu,hb,mul_zero,zero_mul,
    zero_add,zero_sub]

theorem bil_bound {U : Finset ι} (u v : ι → ℂ) {F : ι → ι → ℂ} {L : ℝ}
    (hF : ∀ x ∈ U, ∀ y ∈ U, ‖F x y‖ ≤ L) : ‖bil U u v F‖ ≤ size U u * size U v * L := by
  unfold bil size
  rw [sum_mul, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x hx => ?_)
  rw [mul_sum,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y hy => ?_)
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_left (hF x hx y hy) (by positivity)

def drift (U : Finset ι) (u m l : ι → ℂ) :=
  dot U u m * U.card + dot U u l * dot U l m

theorem drift_sum (U : Finset ι) (I : Finset J) (a : J → ι → ℂ) (m l : ι → ℂ) :
    ∑ i ∈ I, drift U (noise I a i) m l = 0 := by
  simp only [drift,sum_add_distrib,← sum_mul,dot_zero,zero_mul,zero_add]

theorem project_identity {U : Finset ι} {A B u v m l : ι → ℂ}
    (hA : u + m = A) (hB : v + l = B)
    (hu : ∑ x ∈ U, u x = 0) (hb : ∑ y ∈ U, B y = 0)
    (hn : ∑ y ∈ U, ‖B y‖ ^ 2 = U.card) :
    dot U u u * U.card + dot U u B * conj (dot U u B) + drift U u m l =
      -(bil U u l (prodGap A B)) - bil U u v (prodGap A B) -
      dot U u B * dot U v m - dot U u v * dot U l m := by
  have hb2 : bil U u B (prodGap A B) =
      bil U u v (prodGap A B) + bil U u l (prodGap A B) := by
    have e : ∀ x y, u x * B y = u x * v y + u x * l y := fun x y => by
      rw [← hB, Pi.add_apply, mul_add]
    simp only [bil,e,add_mul,sum_add_distrib]
  rw [bil_identity A B u hu hb, dot_self U B, hn, Complex.ofReal_natCast,
    show dot U u A = dot U u u + dot U u m by rw [← hA,dot_add],
    show dot U B A = conj (dot U u B) + dot U B m by rw [← hA,dot_add,dot_flip U u B],
    show dot U B m = dot U v m + dot U l m by rw [← hB,dot_add_left]] at hb2
  unfold drift
  have e : dot U u l = dot U u B - dot U u v := by rw [← hB,dot_add,add_sub_cancel_left]
  rw [e]
  linear_combination -hb2


theorem product_scale {U : Finset ι} {A B : ι → ℂ} {R : ℝ}
    (ha : ∀ x ∈ U, ‖A x‖ ≤ R) (hb : ∀ x ∈ U, ‖B x‖ ≤ R) :
    ∀ x ∈ U, ∀ y ∈ U, ‖prodGap A B x y‖ ≤ 4 * R ^ 2 := by
  intro x hx y hy
  unfold prodGap
  rw [norm_mul]
  refine le_trans (mul_le_mul ((norm_sub_le _ _).trans (add_le_add (ha x hx) (ha y hy)))
    ((norm_sub_le _ _).trans (add_le_add (hb x hx) (hb y hy))) (norm_nonneg _)
    (add_nonneg ((norm_nonneg _).trans (ha x hx)) ((norm_nonneg _).trans (ha y hy)))) ?_
  exact le_of_eq (by ring)

theorem project_bound {U : Finset ι} {A B u v m l : ι → ℂ} {R : ℝ}
    (hA : u + m = A) (hB : v + l = B)
    (hu : ∑ x ∈ U, u x = 0) (hb : ∑ y ∈ U, B y = 0)
    (hn : ∑ y ∈ U, ‖B y‖ ^ 2 = U.card)
    (ha' : ∀ x ∈ U, ‖A x‖ ≤ R) (hb' : ∀ x ∈ U, ‖B x‖ ≤ R)
    (hm : ∀ x ∈ U, ‖m x‖ ≤ R) (hl : ∀ x ∈ U, ‖l x‖ ≤ R)
    {τ : ℝ} (ht : 0 < τ) (hR : 0 < R) :
    (∑ x ∈ U, ‖u x‖ ^ 2) * U.card + (drift U u m l).re ≤
      ‖bil U u l (prodGap A B)‖ + (10 * R ^ 2 + 2 * R ^ 6 / τ) * interaction U u v + τ * (U.card : ℝ) ^ 2 := by
  have h := congrArg Complex.re (project_identity hA hB hu hb hn)
  simp only [dot_self U u, Complex.add_re,Complex.sub_re,Complex.neg_re,Complex.mul_conj,
    Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero] at h
  have e₁ := bil_bound u v (product_scale ha' hb')
  have e₂ : ‖dot U u B * dot U v m‖ ≤ size U u * size U v * R ^ 2 := by
    rw [norm_mul]
    refine le_trans (mul_le_mul (dot_bound u hb') (dot_bound v hm) (norm_nonneg _)
      ((norm_nonneg _).trans (dot_bound u hb'))) ?_
    exact le_of_eq (by ring)
  have e₃ : ‖dot U u v * dot U l m‖ ≤
      τ * (U.card : ℝ) ^ 2 + (R ^ 6 / τ) * (size U u * size U v) := by
    have a : ‖dot U u v‖ ≤ size U u * (R+R) := by
      refine dot_bound u fun x hx => ?_
      have e : v = B - l := by rw [← hB, add_sub_cancel_right]
      rw [e,Pi.sub_apply]
      exact (norm_sub_le _ _).trans (add_le_add (hb' x hx) (hl x hx))
    have b : ‖dot U u v‖ ≤ size U v * (R+R) := by
      rw [dot_flip U v u, RCLike.norm_conj]
      refine dot_bound v fun x hx => ?_
      have e : u = A - m := by rw [← hA, add_sub_cancel_right]
      rw [e,Pi.sub_apply]
      exact (norm_sub_le _ _).trans (add_le_add (ha' x hx) (hm x hx))
    have e' : ‖dot U l m‖ ≤ U.card * R ^ 2 := by
      unfold dot
      refine (norm_sum_le _ _).trans ?_
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun x hx => ?_
      rw [norm_mul, RCLike.norm_conj,sq]
      exact mul_le_mul (hl x hx) (hm x hx) (norm_nonneg _) ((norm_nonneg _).trans (hl x hx))
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left e' (norm_nonneg _)).trans ?_
    have hh := mul_le_mul a b (norm_nonneg _) ((norm_nonneg _).trans a)
    field_simp
    linarith only [sq_nonneg (2 * τ * U.card - ‖dot U u v‖ * R ^ 2),
      mul_le_mul_of_nonneg_right hh (show 0 ≤ R ^ 4 by positivity)]
  have pos : 0 ≤ interaction U u v := by unfold interaction; positivity
  have e₄ : 5 * R ^ 2 * (size U u * size U v) ≤ 10 * R ^ 2 * interaction U u v := by
    linarith only [mul_le_mul_of_nonneg_left (product_bound U u v) (sq_nonneg R),
      mul_nonneg (sq_nonneg R) pos]
  have e₅ : R ^ 6 / τ * (size U u * size U v) ≤ 2 * R ^ 6 / τ * interaction U u v := by
    rw [mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left (product_bound U u v)
      (by positivity : 0 ≤ R ^ 6 / τ), mul_nonneg (by positivity : 0 ≤ R ^ 6 / τ) pos]
  have aux (z : ℂ) : -z.re ≤ ‖z‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm z)
  simp only [← Complex.mul_re] at h
  linarith only [h,Complex.normSq_nonneg (dot U u B),e₁,e₂,e₃,e₄,e₅,
    aux (bil U u l (prodGap A B)),aux (bil U u v (prodGap A B)),
    aux (dot U u B * dot U v m),aux (dot U u v * dot U l m)]


theorem noise_centered {U : Finset ι} {I : Finset J} {a : J → ι → ℂ}
    (ha : ∀ i ∈ I, ∑ x ∈ U, a i x = 0) (i : J) (hi : i ∈ I) :
    ∑ x ∈ U, noise I a i x = 0 := by
  simp only [noise, center, mean, sum_sub_distrib, ha i hi, ← sum_div]
  rw [sum_comm, sum_eq_zero ha, zero_div, sub_zero]

def mixed (U : Finset ι) (I : Finset J) (a b : J → ι → ℂ) :=
  ∑ i ∈ I, interaction U (noise I a i) (noise I b i)

theorem sum_project {U : Finset ι} {I : Finset J} {a b : J → ι → ℂ}
    {R τ : ℝ} (ht : 0 < τ) (hR : 0 < R)
    (ha : ∀ i ∈ I, ∑ x ∈ U, a i x = 0) (hb : ∀ i ∈ I, ∑ x ∈ U, b i x = 0)
    (hn : ∀ i ∈ I, ∑ x ∈ U, ‖b i x‖ ^ 2 = U.card)
    (ha' : ∀ i ∈ I, ∀ x ∈ U, ‖a i x‖ ≤ R) (hb' : ∀ i ∈ I, ∀ x ∈ U, ‖b i x‖ ≤ R) :
    scatter U a I * U.card ≤
      (∑ i ∈ I, ‖bil U (noise I a i) (center I b) (prodGap (a i) (b i))‖) +
      (10 * R ^ 2 + 2 * R ^ 6 / τ) * mixed U I a b + I.card * (τ * (U.card : ℝ) ^ 2) := by
  have e (f : J → ι → ℂ) (i : J) : noise I f i + center I f = f i := by
    ext x
    simp [noise]
  have h := sum_le_sum fun i hi => project_bound (e a i) (e b i) (noise_centered ha i hi)
    (hb i hi) (hn i hi) (ha' i hi) (hb' i hi)
    (fun x hx => center_norm hR.le fun j hj => ha' j hj x hx)
    (fun x hx => center_norm hR.le fun j hj => hb' j hj x hx) ht hR
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, ← Complex.re_sum, drift_sum,
    Complex.zero_re, add_zero,sum_const,nsmul_eq_mul] at h
  unfold scatter mixed
  rw [sum_comm (s := U)]
  simpa only [mul_assoc] using h

end
end Erdos657.Packing
