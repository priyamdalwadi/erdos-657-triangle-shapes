import RichScale

/-!
# Fluctuations of the balanced diagonal weights

Recentering a squared residual leaves the centered raw square and
two linear terms against the mean. This transfers uniform bounds on
subsets of columns to the intensity test and its absolute Gram mass.
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Packing
open scoped Classical ComplexConjugate

variable {ι J : Type} {U : Finset ι} {I : Finset J}
  {a b : J → ι → ℂ} {B R L t δ : ℝ}

def energyCol (a : J → ι → ℂ) (i : J) (x : ι) : ℂ := (‖a i x‖ ^ 2 : ℝ)

private theorem energy_expand (I : Finset J) (a : J → ι → ℂ) (i : J) (x : ι) :
    energyCol (noise I a) i x =
      energyCol a i x - noise I a i x * conj (center I a x) -
        conj (noise I a i x) * center I a x - center I a x * conj (center I a x) := by
  have h (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.sq_norm, Complex.mul_conj]
  simp only [energyCol, h, noise, map_sub]
  ring

theorem noise_energyCol (I : Finset J) (a : J → ι → ℂ) (i : J) (x : ι) :
    noise I (energyCol (noise I a)) i x =
      noise I (energyCol a) i x - noise I a i x * conj (center I a x) -
        conj (noise I a i x) * center I a x := by
  have hc : center I (energyCol (noise I a)) x =
      center I (energyCol a) x - center I a x * conj (center I a x) := by
    rcases I.eq_empty_or_nonempty with hi|hi
    · simp [hi, center, Erdos657.Derivative.mean]
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (card_pos.mpr hi).ne' : (I.card : ℂ) ≠ 0)
    rw [sum_center, mul_sub, sum_center]
    simp only [energy_expand, sum_sub_distrib, ← sum_mul, ← map_sum, noise_sum, map_zero,
      zero_mul, sub_zero, sum_const, nsmul_eq_mul, mul_assoc]
  rw [noise, hc, energy_expand]
  simp only [noise]
  ring

theorem small_energyCol (hR : 0 ≤ R)
    (ha : ∀ i ∈ I, ∀ x ∈ U, ‖a i x‖ ≤ R)
    (hs : Small U I (noise I a) B) (he : Small U I (noise I (energyCol a)) B) :
    Small U I (noise I (energyCol (noise I a))) ((1 + 2 * R) * B) := by
  intro S hS
  have h (x : ι) (hx : x ∈ U) :
      ‖∑ i ∈ S, noise I (energyCol (noise I a)) i x‖ ≤
        ‖∑ i ∈ S, noise I (energyCol a) i x‖ + 2 * R * ‖∑ i ∈ S, noise I a i x‖ := by
    simp only [noise_energyCol, sum_sub_distrib, ← sum_mul, ← map_sum]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
    have hc := center_norm hR (fun i hi => ha i hi x hx)
    linarith only [mul_le_mul_of_nonneg_left hc (norm_nonneg (∑ i ∈ S, noise I a i x))]
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib, ← mul_sum, add_mul, one_mul]
  exact add_le_add (he S hS) (mul_le_mul_of_nonneg_left (hs S hS) (by positivity))

private theorem noise_stretched (ht : 0 < t) (I : Finset J) (a b : J → ι → ℂ)
    (i : J) (x : ι) :
    noise I (fun j y => (intensity (stretch t a) (stretch t⁻¹ b) j y : ℂ)) i x =
      (t : ℂ) * noise I (energyCol a) i x +
        (t⁻¹ : ℝ) * noise I (energyCol b) i x := by
  simp only [noise, center, Erdos657.Derivative.mean, intensity, stretch, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ht.le,
    Real.sq_sqrt (inv_nonneg.mpr ht.le), Complex.ofReal_add, Complex.ofReal_mul,
    sum_add_distrib, ← mul_sum, energyCol]
  ring

theorem small_stretched_intensity (ht : 0 < t) (ht' : t ≤ L) (hi : t⁻¹ ≤ L) (hR : 1 ≤ R)
    (ha : ∀ i ∈ I, ∀ x ∈ U, ‖a i x‖ ≤ R) (hb : ∀ i ∈ I, ∀ x ∈ U, ‖b i x‖ ≤ R)
    (sa : Small U I (noise I a) B) (sb : Small U I (noise I b) B)
    (ea : Small U I (noise I (energyCol a)) B) (eb : Small U I (noise I (energyCol b)) B) :
    Small U I (noise I (fun i x =>
      (intensity (stretch t (noise I a)) (stretch t⁻¹ (noise I b)) i x : ℂ)))
      (2 * L * (1 + 2 * R) * B) := by
  intro S hS
  have h (x : ι) (_hx : x ∈ U) :
      ‖∑ i ∈ S, noise I (fun j y =>
        (intensity (stretch t (noise I a)) (stretch t⁻¹ (noise I b)) j y : ℂ)) i x‖ ≤
      L * ‖∑ i ∈ S, noise I (energyCol (noise I a)) i x‖ +
        L * ‖∑ i ∈ S, noise I (energyCol (noise I b)) i x‖ := by
    simp only [noise_stretched ht, sum_add_distrib, ← mul_sum]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
      abs_of_pos (inv_pos.mpr ht)]
    exact add_le_add (mul_le_mul_of_nonneg_right ht' (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have hr := zero_le_one.trans hR
  have hl := (ht.trans_le ht').le
  exact (add_le_add (mul_le_mul_of_nonneg_left (small_energyCol hr ha sa ea S hS) hl)
    (mul_le_mul_of_nonneg_left (small_energyCol hr hb sb eb S hS) hl)).trans_eq (by ring)

theorem stretched_intensity_norm (ht : 0 < t) (ht' : t ≤ L) (hi : t⁻¹ ≤ L) (hR : 1 ≤ R)
    (ha : ∀ i ∈ I, ∀ x ∈ U, ‖a i x‖ ≤ R) (hb : ∀ i ∈ I, ∀ x ∈ U, ‖b i x‖ ≤ R)
    (i : J) (hi' : i ∈ I) (x : ι) (hx : x ∈ U) :
    ‖(intensity (stretch t (noise I a)) (stretch t⁻¹ (noise I b)) i x : ℂ)‖ ≤
      8 * L * R ^ 2 := by
  have hl := (ht.trans_le ht').le
  have hr := zero_le_one.trans hR
  have hu := noise_norm hr (fun j hj => ha j hj x hx) i hi'
  have hv := noise_norm hr (fun j hj => hb j hj x hx) i hi'
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by unfold intensity; positivity)]
  simp only [intensity, stretch, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt ht.le, Real.sq_sqrt (inv_nonneg.mpr ht.le)]
  exact (add_le_add
    (mul_le_mul ht' (pow_le_pow_left₀ (norm_nonneg _) hu 2) (sq_nonneg _) hl)
    (mul_le_mul hi (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg _) hl)).trans_eq (by ring)

theorem mass_stretched_intensity (ht : 0 < t) (ht' : t ≤ L) (hi : t⁻¹ ≤ L) (hR : 1 ≤ R)
    (ha : ∀ i ∈ I, ∀ x ∈ U, ‖a i x‖ ≤ R) (hb : ∀ i ∈ I, ∀ x ∈ U, ‖b i x‖ ≤ R)
    (sa : Small U I (noise I a) (δ * I.card * U.card))
    (sb : Small U I (noise I b) (δ * I.card * U.card))
    (ea : Small U I (noise I (energyCol a)) (δ * I.card * U.card))
    (eb : Small U I (noise I (energyCol b)) (δ * I.card * U.card)) :
    mass U I (noise I (fun i x =>
      (intensity (stretch t (noise I a)) (stretch t⁻¹ (noise I b)) i x : ℂ))) ≤
      (128 * L ^ 2 * R ^ 2 * (1 + 2 * R) * δ) * I.card * (U.card : ℝ) ^ 2 := by
  have hl := ht.trans_le ht'
  have h := small_stretched_intensity ht ht' hi hR ha hb sa sb ea eb
  have hn : 0 ≤ 8 * L * R ^ 2 := by positivity
  refine (h.gram_mass (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hn) ?_).trans_eq (by ring)
  intro i hI x hx
  exact noise_norm hn (fun j hj => stretched_intensity_norm ht ht' hi hR ha hb j hj x hx) i hI

end Erdos657.Geometry
