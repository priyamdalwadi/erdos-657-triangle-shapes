import Erdos657.Core
import Mathlib.Data.Complex.BigOperators

/-!
# Pointwise control of the derivative and normalized secants

The finite estimates (2), (3) and (5) of `structure/ATLAS.md` are written
with squared norms. We use ordered pairs. Thus a class with `α m` unordered
edges has `2 α m` representatives in the double sum. The argument works on
one row at a time and does not require an enumeration of the classes.
-/

namespace Erdos657.Derivative
open Finset Rigidity
open scoped Classical ComplexConjugate

noncomputable section

abbrev Vec := ℂ × ℂ

variable {ι Λ : Type*}

def energy (v : Vec) : ℝ := ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2

def polar (p v : Vec) : ℂ := p.1 * v.2 + p.2 * v.1

def meanEnergy (U : Finset ι) (V : ι → Vec) : ℝ :=
  (∑ i ∈ U, energy (V i)) / U.card

def fiber (U : Finset ι) (d : ι → ι → Λ) (r : Λ) : Finset (ι × ι) :=
  (U ×ˢ U).filter fun p => d p.1 p.2 = r

/-- The matching condition is used only on the selected row. The parameter
`α` counts representatives in the ordered square. -/
structure RichRow (U J : Finset ι) (d : ι → ι → Λ) (i : ι) (α : ℝ) : Prop where
  mem : i ∈ U
  sub : J ⊆ U
  inj : Set.InjOn (d i) J
  rich : ∀ j ∈ J, α * U.card ≤ ((fiber U d (d i j)).card : ℝ)

/-- An upper bound for the maximum absolute comparison error in the
linearized equations. -/
def Defect (U : Finset ι) (d : ι → ι → Λ) (X V : ι → Vec) (τ : ℝ) : Prop :=
  ∀ i ∈ U, ∀ j ∈ U, ∀ a ∈ U, ∀ b ∈ U, d i j = d a b →
    ‖variation X V i j - variation X V a b‖ ≤ τ

/-- A uniform lower bound on the polarized second moment about any center.
The normalization here uses the size of the full chart. -/
def Coercive (U J : Finset ι) (X : ι → Vec) (κ : ℝ) : Prop :=
  ∀ (v : Vec) (c : ℂ), κ * U.card * energy v ≤ ∑ j ∈ J, ‖polar (X j) v - c‖ ^ 2

theorem energy_nonneg (v : Vec) : 0 ≤ energy v := by unfold energy; positivity

private theorem add_bound (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  calc
    _ ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ ≤ _ := by nlinarith only [sq_nonneg (‖a‖ - ‖b‖)]

private theorem sub_bound (a b : ℂ) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  simpa only [sub_eq_add_neg, norm_neg] using add_bound a (-b)

theorem energy_sub (v w : Vec) : energy (v - w) ≤ 2 * (energy v + energy w) := by
  simp only [energy, Prod.fst_sub, Prod.snd_sub]
  linarith only [sub_bound v.1 w.1, sub_bound v.2 w.2]

theorem polar_bound (p v : Vec) : ‖polar p v‖ ^ 2 ≤ 2 * energy p * energy v := by
  refine (add_bound _ _).trans ?_
  rw [norm_mul, norm_mul, mul_pow, mul_pow]
  unfold energy
  nlinarith only [mul_nonneg (sq_nonneg ‖p.1‖) (sq_nonneg ‖v.1‖),
    mul_nonneg (sq_nonneg ‖p.2‖) (sq_nonneg ‖v.2‖)]

private theorem polar_sub (x y v : Vec) :
    polar (x - y) v = polar x v - polar y v := by
  simp only [polar, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem variation_sub (X V : ι → Vec) (i j : ι) :
    variation X V i j = polar (X i - X j) (V i) - polar (X i - X j) (V j) := by
  simp only [variation, polar, Prod.fst_sub, Prod.snd_sub]
  ring

section Variance

def mean (J : Finset ι) (f : ι → ℂ) := (∑ j ∈ J, f j) / J.card

theorem centered_min (J : Finset ι) (f : ι → ℂ) (c : ℂ) :
    ∑ j ∈ J, ‖f j - mean J f‖ ^ 2 ≤ ∑ j ∈ J, ‖f j - c‖ ^ 2 := by
  obtain h | h := J.eq_empty_or_nonempty
  · simp [h]
  let μ := mean J f
  have hs : (∑ j ∈ J, (f j - μ)) = 0 := by
    have hn : (J.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr h).ne'
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ hn).symm
  have term (j : ι) : ‖f j - c‖ ^ 2 =
      ‖f j - μ‖ ^ 2 + ‖c - μ‖ ^ 2 - 2 * ((f j - μ) * conj (c - μ)).re := by
    simp only [Complex.sq_norm]
    rw [← Complex.normSq_sub, sub_sub_sub_cancel_right]
  simp_rw [term]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← Complex.re_sum, ← sum_mul, hs]
  simp only [zero_mul, Complex.zero_re, mul_zero, sub_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

/-- A centered variance bound on at least half the chart gives the
uncentered row bound with a loss of at most two. -/
theorem coercive_of_variance {U J : Finset ι} {X : ι → Vec} {κ : ℝ}
    (hκ : 0 ≤ κ) (hsize : U.card ≤ 2 * J.card)
    (h : ∀ v : Vec, κ * J.card * energy v ≤
      ∑ j ∈ J, ‖polar (X j) v - mean J (fun k => polar (X k) v)‖ ^ 2) :
    Coercive U J X (κ / 2) := by
  intro v c
  refine le_trans ?_ ((h v).trans (centered_min J (fun k => polar (X k) v) c))
  have hle : (U.card : ℝ) ≤ 2 * (J.card : ℝ) := by exact_mod_cast hsize
  apply mul_le_mul_of_nonneg_right _ (energy_nonneg v)
  linarith only [mul_le_mul_of_nonneg_left hle hκ]

end Variance

section Row

variable {U J : Finset ι} {d : ι → ι → Λ} {X V : ι → Vec} {i : ι} {α R κ τ : ℝ}

/-- Each row entry can be charged to all of its representatives. Distinct
neighbors use disjoint classes, so every ordered pair is charged at most once. -/
theorem row_comparison (hr : RichRow U J d i α) (hdef : Defect U d X V τ) :
    α * U.card * (∑ j ∈ J, ‖variation X V i j‖ ^ 2) ≤
      ∑ p ∈ U ×ˢ U, (2 * ‖variation X V p.1 p.2‖ ^ 2 + 2 * τ ^ 2) := by
  let F (j : ι) := fiber U d (d i j)
  let w (p : ι × ι) := 2 * ‖variation X V p.1 p.2‖ ^ 2 + 2 * τ ^ 2
  have hdisj : Set.PairwiseDisjoint (J : Set ι) F := by
    intro a ha b hb hab
    refine disjoint_left.mpr fun p hp hp' => hab (hr.inj ha hb ?_)
    exact (mem_filter.mp hp).2.symm.trans (mem_filter.mp hp').2
  have hsub : J.biUnion F ⊆ U ×ˢ U := by
    intro p hp
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hj).1
  calc
    _ ≤ ∑ p ∈ J.biUnion F, w p := by
      rw [sum_biUnion hdisj, mul_sum]
      refine sum_le_sum fun j hj => ?_
      calc
        _ ≤ (F j).card * ‖variation X V i j‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hr.rich j hj) (sq_nonneg _)
        _ = ∑ _p ∈ F j, ‖variation X V i j‖ ^ 2 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨hp', heq⟩ := mem_filter.mp hp
          obtain ⟨ha, hb⟩ := mem_product.mp hp'
          have ht := hdef i hr.mem j (hr.sub hj) _ ha _ hb heq.symm
          let a := variation X V i j
          let b := variation X V p.1 p.2
          have hle : ‖a - b‖ ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
          have htri := add_bound (a - b) b
          rw [sub_add_cancel] at htri
          change ‖a‖ ^ 2 ≤ 2 * ‖b‖ ^ 2 + 2 * τ ^ 2
          linarith only [hle, htri]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold w; positivity)

private theorem variation_bound {j : ι} (hR : energy (X i - X j) ≤ R) (V : ι → Vec) :
    ‖variation X V i j‖ ^ 2 ≤ 4 * R * (energy (V i) + energy (V j)) := by
  have hr := (energy_nonneg _).trans hR
  calc
    _ ≤ 2 * energy (X i - X j) * energy (V i - V j) :=
      polar_bound (X i - X j) (V i - V j)
    _ ≤ 2 * R * (2 * (energy (V i) + energy (V j))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hR (by norm_num)) (energy_sub _ _)
        (energy_nonneg _) (by positivity)
    _ = _ := by ring

private theorem total_bound (hR : ∀ a ∈ U, ∀ b ∈ U, energy (X a - X b) ≤ R)
    (V : ι → Vec) :
    (∑ p ∈ U ×ˢ U, ‖variation X V p.1 p.2‖ ^ 2) ≤
      8 * R * U.card * (∑ j ∈ U, energy (V j)) := by
  calc
    _ ≤ ∑ p ∈ U ×ˢ U, 4 * R * (energy (V p.1) + energy (V p.2)) := by
      refine sum_le_sum fun p hp => ?_
      exact variation_bound (hR _ (mem_product.mp hp).1 _ (mem_product.mp hp).2) V
    _ = _ := by
      rw [← mul_sum, sum_add_distrib, sum_product, sum_product_right U U (fun p => energy (V p.2))]
      simp only [sum_const, nsmul_eq_mul, ← mul_sum]
      ring

private theorem row_lower (hr : RichRow U J d i α)
    (hR : ∀ a ∈ U, ∀ b ∈ U, energy (X a - X b) ≤ R)
    (hcov : Coercive U J X κ) (V : ι → Vec) :
    κ * U.card * energy (V i) ≤
      2 * (∑ j ∈ J, ‖variation X V i j‖ ^ 2) + 4 * R * (∑ j ∈ U, energy (V j)) := by
  have hR0 := (energy_nonneg _).trans (hR i hr.mem i hr.mem)
  refine (hcov (V i) (polar (X i) (V i))).trans ?_
  calc
    _ ≤ ∑ j ∈ J, (2 * ‖variation X V i j‖ ^ 2 + 4 * R * energy (V j)) := by
      refine sum_le_sum fun j hj => ?_
      rw [norm_sub_rev, ← polar_sub, variation_sub]
      let a := polar (X i - X j) (V i)
      let b := polar (X i - X j) (V j)
      have h := add_bound (a - b) b
      rw [sub_add_cancel] at h
      have hb : ‖b‖ ^ 2 ≤ 2 * R * energy (V j) :=
        (polar_bound _ _).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hR i hr.mem j (hr.sub hj)) (by norm_num)) (energy_nonneg _))
      change ‖a‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 + 4 * R * energy (V j)
      linarith only [h, hb]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hr.sub fun _ _ _ => energy_nonneg _) (by positivity))

/-- The squared form of the maximum norm estimate (5). The constant is
independent of the number of labels and the number of distance classes. -/
theorem derivative_bound (hr : RichRow U J d i α) (hα : 0 < α)
    (hR : ∀ a ∈ U, ∀ b ∈ U, energy (X a - X b) ≤ R)
    (hcov : Coercive U J X κ) (hdef : Defect U d X V τ) :
    α * κ * energy (V i) ≤ (32 + 4 * α) * R * meanEnergy U V + 4 * τ ^ 2 := by
  have hn : (0 : ℝ) < U.card := Nat.cast_pos.mpr (card_pos.mpr ⟨i, hr.mem⟩)
  have hu := row_comparison hr hdef
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_product, Nat.cast_mul] at hu
  have ht := total_bound hR V
  have hl := mul_le_mul_of_nonneg_left (row_lower hr hR hcov V)
    (show 0 ≤ α * (U.card : ℝ) by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (U.card : ℝ) ^ 2 by positivity)
  calc
    _ ≤ (U.card : ℝ) * ((32 + 4 * α) * R * (∑ j ∈ U, energy (V j)) +
        4 * U.card * τ ^ 2) := by
      linarith only [hu, ht, hl]
    _ = _ := by unfold meanEnergy; field_simp

end Row

section Midpoint

variable {U J : Finset ι} {X Y : ι → Vec} {κ R : ℝ}

theorem gap_eq (U : Finset ι) (X Y : ι → Vec) :
    Core.gap U X Y = (∑ i ∈ U, energy (X i - Y i)) / U.card := rfl

private theorem midpoint_error (X Y : ι → Vec) (i : ι) :
    4 * energy (X i - midpoint X Y i) = energy (X i - Y i) := by
  have h (x y : ℂ) : x - (x + y) / 2 = (x - y) / 2 := by ring
  simp only [energy, Prod.fst_sub, Prod.snd_sub, Rigidity.midpoint, h, norm_div, Complex.norm_two]
  ring

private theorem midpoint_term (X Y : ι → Vec) (v : Vec) (c : ℂ) (i : ι) :
    ‖polar (X i) v - c‖ ^ 2 ≤ 2 * ‖polar (midpoint X Y i) v - c‖ ^ 2 +
      energy (X i - Y i) * energy v := by
  have hh := add_bound (polar (X i - midpoint X Y i) v) (polar (midpoint X Y i) v - c)
  rw [polar_sub, sub_add_sub_cancel] at hh
  have hp := polar_bound (X i - midpoint X Y i) v
  rw [polar_sub] at hp
  rw [← midpoint_error]
  linarith only [hh, hp]

/-- Small *average* distance suffices for the midpoint to retain a uniform
variance bound. No pointwise bound on the difference is required here. -/
theorem midpoint_coercive (hn : U.Nonempty) (hj : J ⊆ U)
    (hcov : Coercive U J X κ) (hgap : Core.gap U X Y ≤ κ / 2) :
    Coercive U J (midpoint X Y) (κ / 4) := by
  intro v c
  rw [gap_eq] at hgap
  have hN : (0 : ℝ) < U.card := Nat.cast_pos.mpr (card_pos.mpr hn)
  have hs := (div_le_iff₀ hN).mp hgap
  have ht : ∑ j ∈ J, energy (X j - Y j) ≤ κ / 2 * U.card :=
    (sum_le_sum_of_subset_of_nonneg hj (fun _ _ _ => energy_nonneg _)).trans hs
  have h := (hcov v c).trans (sum_le_sum fun j _ => midpoint_term X Y v c j)
  rw [sum_add_distrib, ← mul_sum, ← sum_mul] at h
  linarith only [h, mul_le_mul_of_nonneg_right ht (energy_nonneg v)]

theorem midpoint_diameter (hx : Core.Normalized U R X) (hy : Core.Normalized U R Y) :
    ∀ i ∈ U, ∀ j ∈ U, energy (midpoint X Y i - midpoint X Y j) ≤ 8 * R ^ 2 := by
  have scalar (a b : ℂ) (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) : ‖(a + b) / 2‖ ^ 2 ≤ R ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_div, Complex.norm_two]
    linarith only [norm_add_le a b, ha, hb]
  have bound (i : ι) (hi : i ∈ U) : energy (midpoint X Y i) ≤ 2 * R ^ 2 := by
    obtain ⟨h₁, h₂⟩ := hx.2.2.2.2 i hi
    obtain ⟨h₃, h₄⟩ := hy.2.2.2.2 i hi
    rw [two_mul]
    exact add_le_add (scalar _ _ h₁ h₃) (scalar _ _ h₂ h₄)
  intro i hi j hj
  exact (energy_sub _ _).trans (by linarith only [bound i hi, bound j hj])

theorem meanEnergy_velocity (U : Finset ι) (X Y : ι → Vec) (t : ℂ) :
    meanEnergy U (velocity X Y t) = Core.gap U X Y / ‖t‖ ^ 2 := by
  have hv (i : ι) : energy (velocity X Y t i) = energy (X i - Y i) / ‖t‖ ^ 2 := by
    simp only [velocity, energy, Prod.fst_sub, Prod.snd_sub, norm_div, div_pow]
    rw [norm_sub_rev (Y i).1, norm_sub_rev (Y i).2, add_div]
  unfold meanEnergy
  simp_rw [hv]
  rw [← sum_div, gap_eq, div_right_comm]

def secant (U : Finset ι) (X Y : ι → Vec) :=
  velocity X Y (Real.sqrt (Core.gap U X Y) : ℂ)

theorem secant_unit (hg : 0 < Core.gap U X Y) : meanEnergy U (secant U X Y) = 1 := by
  rw [secant, meanEnergy_velocity, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hg.le, div_self hg.ne']

theorem secant_centered (hx : Core.Normalized U R X) (hy : Core.Normalized U R Y) :
    (∑ i ∈ U, (secant U X Y i).1) = 0 ∧ (∑ i ∈ U, (secant U X Y i).2) = 0 := by
  simp only [secant, velocity, ← sum_div, sum_sub_distrib, hx.1, hx.2.1, hy.1, hy.2.1,
    sub_self, zero_div, and_self]

/-- Zero distance already gives exact equality throughout the chart. -/
theorem agree_of_gap_zero (h : Core.gap U X Y = 0) : ∀ i ∈ U, X i = Y i := by
  intro i hi
  have hN : (U.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr ⟨i, hi⟩).ne'
  rw [gap_eq, div_eq_zero_iff] at h
  have he := (sum_eq_zero_iff_of_nonneg (fun j _ => energy_nonneg (X j - Y j))).mp
    (h.resolve_right hN) i hi
  unfold energy at he
  have h₁ := sq_nonneg ‖(X i - Y i).1‖
  have h₂ := sq_nonneg ‖(X i - Y i).2‖
  exact sub_eq_zero.mp (Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))))

end Midpoint

section Embeddings

variable {U J : Finset ι} {Q : ι → Core.Point}
  {i : ι} {α R κ : ℝ}

def label (Q : ι → Core.Point) (i j : ι) :=
  distSq (Core.split Q i) (Core.split Q j)

theorem row_variation (U : Finset ι) (Q : ι → Core.Point) (f g : Core.Image Q)
    (s t a b : Vec) (r : ℂ) :
    let X := Core.row Q f s t
    let Y := Core.row Q g a b
    Defect U (label Q) (midpoint X Y) (velocity X Y r) 0 := by
  intro X Y i _ j _ u _ v _ h
  have he (m : Core.Image Q) (p q : Vec) :
      distSq (Core.row Q m p q i) (Core.row Q m p q j) =
      distSq (Core.row Q m p q u) (Core.row Q m p q v) := by
    unfold label at h
    simp only [Core.row, Function.comp_apply, distSq_normalize, h]
  rw [variation_eq r (he f s t) (he g a b), sub_self, norm_zero]

/-- Apply (5) to two normalized embedded images. The squared difference
at a single label is bounded by a constant times their mean squared gap.
The scale `r` may be chosen as one or as the root mean squared gap. -/
theorem velocity_bound {f g : Core.Image Q} {s t a b : Vec}
    (hr : RichRow U J (label Q) i α) (hα : 0 < α)
    (hx : Core.Normalized U R (Core.row Q f s t))
    (hy : Core.Normalized U R (Core.row Q g a b))
    (hcov : Coercive U J (Core.row Q f s t) κ)
    (hg : Core.gap U (Core.row Q f s t) (Core.row Q g a b) ≤ κ / 2) (r : ℂ) :
    let X := Core.row Q f s t
    let Y := Core.row Q g a b
    α * κ * energy (velocity X Y r i) ≤
      32 * (32 + 4 * α) * R ^ 2 * (Core.gap U X Y / ‖r‖ ^ 2) := by
  intro X Y
  have hmid := midpoint_coercive ⟨i, hr.mem⟩ hr.sub hcov hg
  have h := derivative_bound hr hα (midpoint_diameter hx hy) hmid
    (row_variation U Q f g s t a b r)
  rw [meanEnergy_velocity] at h
  unfold X Y
  linarith only [h]

/-- A uniform pointwise bound for the unit secant. There is no dependence
on chart size, the field degree, or the distance between the embeddings. -/
theorem secant_bound {f g : Core.Image Q} {s t a b : Vec}
    (hr : RichRow U J (label Q) i α) (hα : 0 < α)
    (hx : Core.Normalized U R (Core.row Q f s t))
    (hy : Core.Normalized U R (Core.row Q g a b))
    (hcov : Coercive U J (Core.row Q f s t) κ)
    (hpos : 0 < Core.gap U (Core.row Q f s t) (Core.row Q g a b))
    (hg : Core.gap U (Core.row Q f s t) (Core.row Q g a b) ≤ κ / 2) :
    α * κ * energy (secant U (Core.row Q f s t) (Core.row Q g a b) i) ≤
      32 * (32 + 4 * α) * R ^ 2 := by
  have h := velocity_bound hr hα hx hy hcov hg
    (Real.sqrt (Core.gap U (Core.row Q f s t) (Core.row Q g a b)) : ℂ)
  dsimp only at h
  have hunit := secant_unit hpos
  unfold secant at hunit
  rw [← meanEnergy_velocity, hunit, mul_one] at h
  exact h

end Embeddings

section Alignment

def corr (U : Finset ι) (x y : ι → ℂ) : ℂ := ∑ i ∈ U, conj (x i) * y i

private theorem corr_self (U : Finset ι) (x : ι → ℂ) :
    corr U x x = ((∑ i ∈ U, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  exact sum_congr rfl fun i _ => by rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]

private theorem corr_gap (U : Finset ι) (x y : ι → ℂ) :
    (∑ i ∈ U, ‖x i - y i‖ ^ 2) =
      (∑ i ∈ U, ‖x i‖ ^ 2) + (∑ i ∈ U, ‖y i‖ ^ 2) - 2 * (corr U x y).re := by
  rw [corr, Complex.re_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [norm_sub_rev, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_sub, mul_comm (y i), add_comm]

/-- A unit phase chosen even when the inner product vanishes. -/
def phase (z : ℂ) := if z = 0 then (1 : ℂ) else conj z / (‖z‖ : ℂ)

theorem phase_norm (z : ℂ) : ‖phase z‖ = 1 := by
  by_cases h : z = 0
  · simp [phase, h]
  rw [phase, if_neg h, norm_div, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h)]

theorem phase_mul (z : ℂ) : phase z * z = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · simp [h]
  rw [phase, if_neg h, div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  apply (div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))).mpr
  ring

private theorem corr_aligned (U : Finset ι) (x y : ι → ℂ) :
    corr U x (fun i => phase (corr U x y) * y i) = (‖corr U x y‖ : ℂ) := by
  rw [← phase_mul]
  let a := phase (corr U x y)
  change (∑ i ∈ U, conj (x i) * (a * y i)) = a * ∑ i ∈ U, conj (x i) * y i
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem aligned_gap_le (U : Finset ι) (x y : ι → ℂ) :
    (∑ i ∈ U, ‖x i - phase (corr U x y) * y i‖ ^ 2) ≤
      ∑ i ∈ U, ‖x i - y i‖ ^ 2 := by
  rw [corr_gap U x (fun i => phase (corr U x y) * y i), corr_gap, corr_aligned]
  simp only [norm_mul, phase_norm, one_mul, Complex.ofReal_re]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num)) _

def Aligned (U : Finset ι) (X Y : ι → Vec) : Prop :=
  (corr U (fun i => (X i).1) (fun i => (Y i).1)).im = 0 ∧
  (corr U (fun i => (X i).2) (fun i => (Y i).2)).im = 0

def rotate (p : Vec) (Y : ι → Vec) (i : ι) : Vec := (p.1 * (Y i).1, p.2 * (Y i).2)

/-- Alignment decreases the gap and preserves both coordinate normalizations. -/
theorem exists_alignment {U : Finset ι} {R : ℝ} (X : ι → Vec) {Y : ι → Vec}
    (hy : Core.Normalized U R Y) :
    ∃ p : Vec, ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ Core.Normalized U R (rotate p Y) ∧
      Aligned U X (rotate p Y) ∧ Core.gap U X (rotate p Y) ≤ Core.gap U X Y := by
  let x₁ := fun i => (X i).1
  let x₂ := fun i => (X i).2
  let y₁ := fun i => (Y i).1
  let y₂ := fun i => (Y i).2
  let p := (phase (corr U x₁ y₁), phase (corr U x₂ y₂))
  refine ⟨p, phase_norm _, phase_norm _, ?_, ?_, ?_⟩
  · simp only [Core.Normalized, rotate, p, norm_mul, phase_norm, one_mul, ← mul_sum,
      hy.1, hy.2.1, mul_zero]
    exact ⟨trivial, trivial, hy.2.2⟩
  · unfold Aligned
    change (corr U x₁ (fun i => phase (corr U x₁ y₁) * y₁ i)).im = 0 ∧
      (corr U x₂ (fun i => phase (corr U x₂ y₂) * y₂ i)).im = 0
    simp only [corr_aligned, Complex.ofReal_im, and_self]
  · unfold Core.gap
    rw [sum_add_distrib, sum_add_distrib]
    exact div_le_div_of_nonneg_right
      (add_le_add (aligned_gap_le U x₁ y₁) (aligned_gap_le U x₂ y₂)) (Nat.cast_nonneg _)

/-- The exact finite orthogonality error used before passing to the limit. -/
theorem corr_velocity {U : Finset ι} {x y : ι → ℂ} (t : ℝ)
    (h : (corr U x y).im = 0)
    (hn : (∑ i ∈ U, ‖x i‖ ^ 2) = ∑ i ∈ U, ‖y i‖ ^ 2) :
    corr U x (fun i => (y i - x i) / (t : ℂ)) =
      ((-(∑ i ∈ U, ‖x i - y i‖ ^ 2) / (2 * t) : ℝ) : ℂ) := by
  have hdiff : corr U x y - corr U x x =
      ((-(∑ i ∈ U, ‖x i - y i‖ ^ 2) / 2 : ℝ) : ℂ) := by
    rw [corr_self, corr_gap, hn]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.ofReal_re]
      ring
    · simp only [Complex.sub_im, h, Complex.ofReal_im, sub_zero]
  calc
    _ = (corr U x y - corr U x x) / (t : ℂ) := by
      simp only [corr, ← mul_div_assoc, mul_sub, ← sum_div, sum_sub_distrib]
    _ = _ := by rw [hdiff, ← Complex.ofReal_div, div_mul_eq_div_div]

private theorem small_corr {U : Finset ι} {x y : ι → ℂ} {t : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1 / 2) (h : (corr U x y).im = 0)
    (hn : (∑ i ∈ U, ‖x i‖ ^ 2) = ∑ i ∈ U, ‖y i‖ ^ 2)
    (hd : (∑ i ∈ U, ‖x i - y i‖ ^ 2) ≤ t ^ 2 * U.card) :
    ‖corr U x (fun i => (y i - x i) / (t : ℂ))‖ ≤ U.card / 4 := by
  have hpos : 0 ≤ ∑ i ∈ U, ‖x i - y i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [corr_velocity t h hn, Complex.norm_real, norm_div, norm_neg,
    Real.norm_of_nonneg hpos, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * t)]
  apply (div_le_iff₀ (by positivity : 0 < 2 * t)).mpr
  have hle := mul_le_mul_of_nonneg_right ht' (show 0 ≤ t * U.card by positivity)
  exact hd.trans (by nlinarith only [hle])

private theorem scalar_residual {U : Finset ι} {x v : ι → ℂ}
    (hx : (∑ i ∈ U, ‖x i‖ ^ 2) = U.card)
    (h : ‖corr U x v‖ ≤ U.card / 4) (a : ℂ) :
    (∑ i ∈ U, ‖v i‖ ^ 2) - U.card / 16 ≤ ∑ i ∈ U, ‖a * x i - v i‖ ^ 2 := by
  have hc : corr U (fun i => a * x i) v = conj a * corr U x v := by
    simp only [corr, map_mul, mul_sum, mul_assoc]
  have he : (∑ i ∈ U, ‖a * x i‖ ^ 2) = ‖a‖ ^ 2 * U.card := by
    simp only [norm_mul, mul_pow, ← mul_sum, hx]
  have hcross := Complex.re_le_norm (conj a * corr U x v)
  rw [norm_mul, Complex.norm_conj] at hcross
  rw [corr_gap U (fun i => a * x i) v, he, hc]
  nlinarith only [hcross, mul_le_mul_of_nonneg_left h (norm_nonneg a),
    mul_nonneg (Nat.cast_nonneg U.card : (0 : ℝ) ≤ _) (sq_nonneg (‖a‖ - 1 / 4))]

def residual (U : Finset ι) (X V : ι → Vec) (a : Vec) : ℝ :=
  ∑ i ∈ U, energy (rotate a X i - V i)

/-- Phase alignment makes the unit secant quantitatively transverse to
diagonal velocities. A centered affine velocity has no translation term. -/
theorem secant_residual {U : Finset ι} {R : ℝ} {X Y : ι → Vec}
    (hx : Core.Normalized U R X) (hy : Core.Normalized U R Y)
    (ha : Aligned U X Y) (hg : 0 < Core.gap U X Y) (hs : Core.gap U X Y ≤ 1 / 4)
    (a : Vec) : 7 / 8 * U.card ≤ residual U X (secant U X Y) a := by
  let V := secant U X Y
  let t := Real.sqrt (Core.gap U X Y)
  have ht : 0 < t := Real.sqrt_pos.mpr hg
  have ht2 : t ^ 2 = Core.gap U X Y := Real.sq_sqrt hg.le
  have ht' : t ≤ 1 / 2 := by nlinarith only [ht2, hs]
  have hN : (U.card : ℝ) ≠ 0 := by
    intro hzero
    rw [Core.gap, hzero, div_zero] at hg
    exact hg.false
  have hsum : (∑ i ∈ U, ‖(X i).1 - (Y i).1‖ ^ 2) +
      (∑ i ∈ U, ‖(X i).2 - (Y i).2‖ ^ 2) = t ^ 2 * U.card := by
    rw [ht2, Core.gap, div_mul_cancel₀ _ hN, sum_add_distrib]
  have h₁ : ‖corr U (fun i => (X i).1) (fun i => (V i).1)‖ ≤ U.card / 4 :=
    small_corr ht ht' ha.1 (hx.2.2.1.trans hy.2.2.1.symm)
      ((le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq hsum)
  have h₂ : ‖corr U (fun i => (X i).2) (fun i => (V i).2)‖ ≤ U.card / 4 :=
    small_corr ht ht' ha.2 (hx.2.2.2.1.trans hy.2.2.2.1.symm)
      ((le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq hsum)
  have hunit : (∑ i ∈ U, ‖(V i).1‖ ^ 2) + (∑ i ∈ U, ‖(V i).2‖ ^ 2) = U.card := by
    rw [← sum_add_distrib]
    exact (div_eq_one_iff_eq hN).mp (secant_unit hg)
  change _ ≤ ∑ i ∈ U, (‖a.1 * (X i).1 - (V i).1‖ ^ 2 + ‖a.2 * (X i).2 - (V i).2‖ ^ 2)
  rw [sum_add_distrib]
  linarith only [hunit, scalar_residual hx.2.2.1 h₁ a.1, scalar_residual hx.2.2.2.1 h₂ a.2]

end Alignment

section Separation

/-- The row multiplicity and variance requirements of Chapter 18, with
variance constant `2κ` to absorb the factor from the size of `J`. -/
def Regular (U : Finset ι) (Q : ι → Core.Point) (X : ι → Vec) (α κ : ℝ) : Prop :=
  ∀ i ∈ U, ∃ J ⊆ U, U.card ≤ 2 * J.card ∧
    (∀ j ∈ J, α * U.card ≤ ((fiber U (label Q) (label Q i j)).card : ℝ)) ∧
    ∀ v : Vec, 2 * κ * J.card * energy v ≤
      ∑ j ∈ J, ‖polar (X j) v - mean J (fun k => polar (X k) v)‖ ^ 2

/-- Boundedly many regular charts suffice. No separation is assumed. -/
def RegularCharts : Prop :=
  ∀ C : ℕ, ∃ A n₀ : ℕ, ∃ R α κ : ℝ, 0 < α ∧ 0 < κ ∧ ∀ P : Finset Core.Point,
    n₀ ≤ P.card → Reduction.Proper P → (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card →
    Selection.RichRows Core.d (Selection.cutoff C P.card) G → ∀ o e : G, e ≠ o →
    let Q := Core.array o e
    ∃ (U : Fin A → Finset G) (k : Core.Image Q → Fin A) (s t : Core.Image Q → Vec),
      (∀ i, 8 * (U i)ᶜ.card < Fintype.card G ∧ 2 * (U i)ᶜ.card < Selection.cutoff C P.card) ∧
      (∀ f, (s f).1 * (s f).2 ≠ 0) ∧
      (∀ f, Core.Normalized (U (k f)) R (Core.row Q f (s f) (t f))) ∧
      ∀ f, Regular (U (k f)) Q (Core.row Q f (s f) (t f)) α κ

/-- Finite consequence sought from the limiting velocity-rigidity argument.
Only a fixed error, here one half in mean square, is needed. In particular
this does not require exact rigidity of any individual finite pattern. -/
def ApproximateRigidity : Prop :=
  ∀ C : ℕ, ∀ R α κ M : ℝ, 0 < α → 0 < κ → ∃ n₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ P : Finset Core.Point, n₀ ≤ P.card → Reduction.Proper P →
    (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card →
    Selection.RichRows Core.d (Selection.cutoff C P.card) G → ∀ o e : G, e ≠ o →
    ∀ U : Finset G, 8 * Uᶜ.card < G.card → 2 * Uᶜ.card < Selection.cutoff C P.card →
    let Q := Core.array o e
    ∀ (f g : Core.Image Q) (s t a b : Vec) (V : G → Vec),
    let X := Core.row Q f s t
    let Y := Core.row Q g a b
    Core.Normalized U R X → Core.Normalized U R Y → Regular U Q X α κ →
    Core.gap U X Y ≤ δ → Defect U (label Q) (midpoint X Y) V 0 →
    meanEnergy U V = 1 → (∑ i ∈ U, (V i).1) = 0 → (∑ i ∈ U, (V i).2) = 0 →
    (∀ i ∈ U, energy (V i) ≤ M) → ∃ c : Vec, residual U X V c ≤ U.card / 2

private theorem rotate_row (Q : ι → Core.Point) (g : Core.Image Q) (a b p : Vec) :
    rotate p (Core.row Q g a b) = Core.row Q g (p * a) (p * b) := by
  funext i
  simp only [rotate, Core.row, Function.comp_apply, Rigidity.normalize, Prod.fst_mul, Prod.snd_mul,
    mul_add, mul_assoc]

private theorem undo_rotation {U : Finset ι} {Q : ι → Core.Point} {f g : Core.Image Q}
    {s t a b p : Vec} (h₁ : ‖p.1‖ = 1) (h₂ : ‖p.2‖ = 1)
    (h : ∀ i ∈ U, Core.row Q f s t i = rotate p (Core.row Q g a b) i) :
    ∃ u v : Vec, ∀ i ∈ U, normalize f u v (Core.split Q i) =
      normalize g a b (Core.split Q i) := by
  have hp : p.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [h₁]; exact one_ne_zero)
  have hq : p.2 ≠ 0 := norm_ne_zero_iff.mp (by rw [h₂]; exact one_ne_zero)
  let q : Vec := (p.1⁻¹, p.2⁻¹)
  refine ⟨q * s, q * t, ?_⟩
  intro i hi
  change Core.row Q f (q * s) (q * t) i = Core.row Q g a b i
  rw [← rotate_row]
  unfold rotate
  rw [h i hi]
  simp [rotate, q, inv_mul_cancel_left₀ hp, inv_mul_cancel_left₀ hq]

private theorem gap_nonneg (U : Finset ι) (X Y : ι → Vec) : 0 ≤ Core.gap U X Y := by
  rw [gap_eq]
  exact div_nonneg (sum_nonneg fun _ _ => energy_nonneg _) (Nat.cast_nonneg _)

/-- The analytic separation input of the core theorem follows from
regular charts and approximate diagonal rigidity of bounded velocities. -/
theorem separation_of_rigidity (charts : RegularCharts) (rigid : ApproximateRigidity) :
    Core.Separation := by
  intro C
  obtain ⟨A, n₁, R, α, κ, hα, hκ, hc⟩ := charts C
  let M := 32 * (32 + 4 * α) * R ^ 2 / (α * κ)
  obtain ⟨n₂, δ, hδ, hv⟩ := rigid C R α κ M hα hκ
  refine ⟨A, n₁ + n₂, R, min δ (min (κ / 2) (1 / 4)), by positivity, ?_⟩
  intro P hn hp hd G hG hl hr o e he
  let Q := Core.array o e
  obtain ⟨U, k, s, t, hU, hscale, hnorm, hreg⟩ := hc P (by omega) hp hd G hG hl hr o e he
  refine ⟨U, k, s, t, hU, hscale, hnorm, ?_⟩
  intro j f g hf hg hclose
  let X := Core.row Q f (s f) (t f)
  let Z := Core.row Q g (s g) (t g)
  have hx : Core.Normalized (U j) R X := hf ▸ hnorm f
  have hz : Core.Normalized (U j) R Z := hg ▸ hnorm g
  have hgood : Regular (U j) Q X α κ := hf ▸ hreg f
  obtain ⟨p, hp₁, hp₂, hy, ha, hle⟩ := exists_alignment X hz
  have hgap := hle.trans (show Core.gap (U j) X Z ≤ _ from hclose.le)
  rcases (gap_nonneg (U j) X (rotate p Z)).eq_or_lt with hzero | hpos
  · exact undo_rotation hp₁ hp₂ (agree_of_gap_zero hzero.symm)
  unfold Z at hy ha hgap hpos
  rw [rotate_row] at hy ha hgap hpos
  let Y := Core.row Q g (p * s g) (p * t g)
  let V := secant (U j) X Y
  obtain ⟨hδ', hκ', hs⟩ := (show Core.gap (U j) X Y ≤ δ ∧
      Core.gap (U j) X Y ≤ κ / 2 ∧ Core.gap (U j) X Y ≤ 1 / 4 from by
        simpa only [le_min_iff] using hgap)
  have hbound (i : G) (hi : i ∈ U j) : energy (V i) ≤ M := by
    obtain ⟨J, hJ, hsize, hrich, hvar⟩ := hgood i hi
    have hrow : RichRow (U j) J (label Q) i α := by
      refine ⟨hi, hJ, ?_, hrich⟩
      intro x _ y _ heq
      exact Subtype.ext (Core.pin_inj hp (hG i.2) (hG x.2) (hG y.2)
        ((Core.split_eq he i x i y).mp heq))
    have hcov : Coercive (U j) J X κ := by
      have h := coercive_of_variance (by positivity : 0 ≤ 2 * κ) hsize hvar
      rwa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h
    apply (le_div_iff₀ (by positivity : 0 < α * κ)).mpr
    rw [mul_comm]
    exact secant_bound hrow hα hx hy hcov hpos hκ'
  have hsize : 8 * (U j)ᶜ.card < G.card := by simpa only [Fintype.card_coe] using (hU j).1
  obtain ⟨hm₁, hm₂⟩ := secant_centered hx hy
  obtain ⟨c, hres⟩ := hv P (by omega) hp hd G hG hl hr o e he (U j) hsize (hU j).2
    f g (s f) (t f) (p * s g) (p * t g) V hx hy hgood hδ'
    (row_variation _ _ _ _ _ _ _ _ _) (secant_unit hpos) hm₁ hm₂ hbound
  have hn' : (0 : ℝ) < (U j).card := by
    by_contra! h
    have hzero : (U j).card = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast h)
    rw [Core.gap, hzero, Nat.cast_zero, div_zero] at hpos
    exact hpos.false
  have hfalse := (secant_residual hx hy ha hpos hs c).trans hres
  exfalso
  linarith only [hfalse, hn']

end Separation
end
end Erdos657.Derivative
