import Erdos657.PackingEnergy

/-!
# Correlation control from finite subsums

For any bounded family of complex vectors, uniform smallness of subsums
in the average L¹ norm bounds the absolute mass of its Gram kernel.
This uses only coordinatewise phase choices and real sign splits.
-/
namespace Erdos657.Packing
open Finset Derivative
open scoped Classical ComplexConjugate
noncomputable section
variable {ι J : Type*}

private theorem split_abs (I : Finset J) (f : J → ℝ) {B : ℝ}
    (h : ∀ S ⊆ I, |∑ i ∈ S, f i| ≤ B) : ∑ i ∈ I, |f i| ≤ 2 * B := by
  let S := I.filter (fun i => 0 ≤ f i)
  have hs : S ⊆ I := filter_subset _ _
  have e : ∑ i ∈ I, |f i| = (∑ i ∈ S, f i) - ∑ i ∈ I \ S, f i := by
    rw [← sum_sdiff hs, add_comm]
    have a : ∑ i ∈ S, |f i| = ∑ i ∈ S, f i :=
      sum_congr rfl fun _ hi => abs_of_nonneg (mem_filter.mp hi).2
    rw [a, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun i hi => abs_of_neg ?_
    exact lt_of_not_ge fun hf => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hf⟩)
  rw [e]
  linarith only [(abs_le.mp (h S hs)).2, (abs_le.mp (h (I \ S) sdiff_subset)).1]

theorem subsum_bound (I : Finset J) (f : J → ℂ) {B : ℝ}
    (h : ∀ S ⊆ I, ‖∑ i ∈ S, f i‖ ≤ B) : ∑ i ∈ I, ‖f i‖ ≤ 4 * B := by
  have hr : ∀ S ⊆ I, |∑ i ∈ S, (f i).re| ≤ B := by
    intro S hs
    rw [← Complex.re_sum]
    exact (Complex.abs_re_le_norm _).trans (h S hs)
  have hi : ∀ S ⊆ I, |∑ i ∈ S, (f i).im| ≤ B := by
    intro S hs
    rw [← Complex.im_sum]
    exact (Complex.abs_im_le_norm _).trans (h S hs)
  refine (sum_le_sum fun i _ => Complex.norm_le_abs_re_add_abs_im (f i)).trans ?_
  rw [sum_add_distrib]
  linarith only [split_abs I _ hr, split_abs I _ hi]

def Small (U : Finset ι) (I : Finset J) (u : J → ι → ℂ) (B : ℝ) : Prop :=
  ∀ S ⊆ I, (∑ y ∈ U, ‖∑ i ∈ S, u i y‖) ≤ B

theorem Small.linear {U : Finset ι} {I : Finset J} {u : J → ι → ℂ} {B : ℝ}
    (h : Small U I u B) (w : ι → ℂ) (hw : ∀ y ∈ U, ‖w y‖ ≤ 1) :
    (∑ i ∈ I, ‖∑ y ∈ U, w y * conj (u i y)‖) ≤ 4 * B := by
  apply subsum_bound
  intro S hs
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (h S hs))
  intro y hy
  rw [← mul_sum, ← map_sum, norm_mul, RCLike.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw y hy)

theorem Small.gram_mass {U : Finset ι} {I : Finset J} {u : J → ι → ℂ} {B R : ℝ}
    (h : Small U I u B) (hR : 0 ≤ R) (hu : ∀ i ∈ I, ∀ x ∈ U, ‖u i x‖ ≤ R) :
    mass U I u ≤ U.card * (R * (4 * B)) := by
  unfold mass
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx => ?_
  let w := fun y => phase (gram I u x y)
  have he : (∑ y ∈ U, ‖gram I u x y‖) =
      ‖∑ i ∈ I, u i x * ∑ y ∈ U, w y * conj (u i y)‖ := by
    have ht : ∑ i ∈ I, u i x * ∑ y ∈ U, w y * conj (u i y) =
        ∑ y ∈ U, w y * gram I u x y := by
      simp only [gram, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => by ring
    rw [ht]
    simp_rw [w, phase_mul]
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.linear w fun y _ => (phase_norm _).le) hR)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hu i hi x hx) (norm_nonneg _)


def center (I : Finset J) (a : J → ι → ℂ) (x : ι) : ℂ :=
  mean I (fun i => a i x)

def noise (I : Finset J) (a : J → ι → ℂ) (i : J) (x : ι) : ℂ :=
  a i x - center I a x

def scatter (U : Finset ι) (a : J → ι → ℂ) (I : Finset J) : ℝ :=
  ∑ x ∈ U, ∑ i ∈ I, ‖noise I a i x‖ ^ 2

theorem sum_center (I : Finset J) (a : J → ι → ℂ) (x : ι) :
    (I.card : ℂ) * center I a x = ∑ i ∈ I, a i x := by
  rcases I.eq_empty_or_nonempty with h|h
  · simp [h]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (card_pos.mpr h).ne')

theorem noise_sum (I : Finset J) (a : J → ι → ℂ) (x : ι) :
    ∑ i ∈ I, noise I a i x = 0 := by
  simp only [noise, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_center, sub_self]

theorem center_norm {I : Finset J} {a : J → ι → ℂ} {x : ι} {R : ℝ}
    (hR : 0 ≤ R) (ha : ∀ i ∈ I, ‖a i x‖ ≤ R) : ‖center I a x‖ ≤ R := by
  rcases I.eq_empty_or_nonempty with h|h
  · simpa [h, center, mean] using hR
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos.mpr h) : (0 : ℝ) < I.card)
  have H := (norm_sum_le I (fun i => a i x)).trans (sum_le_sum ha)
  rw [← sum_center, norm_mul, Complex.norm_natCast, sum_const, nsmul_eq_mul] at H
  exact H

theorem noise_norm {I : Finset J} {a : J → ι → ℂ} {x : ι} {R : ℝ}
    (hR : 0 ≤ R) (ha : ∀ i ∈ I, ‖a i x‖ ≤ R) (i : J) (hi : i ∈ I) :
    ‖noise I a i x‖ ≤ 2 * R := by
  exact (norm_sub_le _ _).trans (by rw [two_mul]; exact add_le_add (ha i hi) (center_norm hR ha))

theorem shift (U : Finset ι) (a : J → ι → ℂ) (S : Finset J) (c : ι → ℂ) :
    (∑ x ∈ U, ∑ i ∈ S, ‖a i x - c x‖ ^ 2) =
      scatter U a S + S.card * ∑ x ∈ U, ‖c x - center S a x‖ ^ 2 := by
  unfold scatter
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have term (i : J) : ‖a i x - c x‖ ^ 2 =
      ‖noise S a i x‖ ^ 2 + ‖c x - center S a x‖ ^ 2 -
      2 * (noise S a i x * conj (c x - center S a x)).re := by
    simp only [Complex.sq_norm, noise]
    rw [← Complex.normSq_sub, sub_sub_sub_cancel_right]
  simp_rw [term]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← Complex.re_sum, ← sum_mul, noise_sum]
  simp

theorem scatter_bound {I : Finset J} {U : Finset ι} {a : J → ι → ℂ} {R : ℝ}
    (ha : ∀ i ∈ I, ∀ x ∈ U, ‖a i x‖ ≤ R) :
    scatter U a I ≤ U.card * (I.card * R ^ 2) := by
  have ht := shift U a I (fun _ => 0)
  simp only [sub_zero, zero_sub, norm_neg] at ht
  refine (le_add_of_nonneg_right (by positivity :
    0 ≤ (I.card : ℝ) * ∑ x ∈ U, ‖center I a x‖ ^ 2)).trans ?_
  rw [← ht, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx => ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (ha i hi x hx) _

theorem scatter_partition {I S : Finset J} (U : Finset ι) (a : J → ι → ℂ) (hs : S ⊆ I) :
    scatter U a S + scatter U a (I \ S) +
      S.card * (∑ x ∈ U, ‖center I a x - center S a x‖ ^ 2) ≤ scatter U a I := by
  have e : scatter U a I = (∑ x ∈ U, ∑ i ∈ S, ‖a i x - center I a x‖ ^ 2) +
      (∑ x ∈ U, ∑ i ∈ I \ S, ‖a i x - center I a x‖ ^ 2) := by
    rw [add_comm, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => (sum_sdiff hs).symm
  rw [e, shift, shift]
  rw [add_right_comm (scatter U a S)]
  exact add_le_add le_rfl (le_add_of_nonneg_right (by positivity))


theorem scatter_drop {U : Finset ι} {I : Finset J} {a : J → ι → ℂ} {t : ℝ}
    (hu : U.Nonempty) (hi : I.Nonempty) (ht : 0 ≤ t)
    (h : ¬ Small U I (noise I a) (t * I.card * U.card)) :
    ∃ S ⊆ I, scatter U a S + scatter U a (I \ S) +
      t ^ 2 * I.card * U.card < scatter U a I := by
  unfold Small at h
  push Not at h
  obtain ⟨S,hs,h⟩ := h
  let f := fun x => ‖center I a x - center S a x‖
  have e (x : ι) : ‖∑ i ∈ S, noise I a i x‖ = (S.card : ℝ) * f x := by
    simp only [noise, sum_sub_distrib, sum_const, nsmul_eq_mul]
    rw [← sum_center S a, ← mul_sub, norm_mul, Complex.norm_natCast, norm_sub_rev]
  simp_rw [e, ← mul_sum] at h
  refine ⟨S,hs,lt_of_lt_of_le (add_lt_add_right ?_ _) (scatter_partition U a hs)⟩
  have cs := sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  have hp : (0:ℝ) < (I.card : ℝ) * U.card :=
    mul_pos (Nat.cast_pos.mpr (card_pos.mpr hi)) (Nat.cast_pos.mpr (card_pos.mpr hu))
  apply lt_of_mul_lt_mul_left _ hp.le
  calc
    _ = (t * I.card * U.card) ^ 2 := by ring
    _ < (S.card * ∑ x ∈ U, f x) ^ 2 := by gcongr
    _ ≤ (S.card : ℝ) ^ 2 * (U.card * ∑ x ∈ U, f x ^ 2) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left cs (sq_nonneg _)
    _ = (S.card : ℝ) * U.card * (S.card * ∑ x ∈ U, f x ^ 2) := by ring
    _ ≤ _ := by
      change _ ≤ (I.card : ℝ) * U.card * (S.card * ∑ x ∈ U, f x ^ 2)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card hs)) (Nat.cast_nonneg _)) (by positivity)

/-- A binary variance-decrement tree. Each nonterminal split costs at least
r per index. At depth k, at most 2^k m indices can have been lost to short
leaves. The score does not need a normalized definition on empty sets. -/
theorem tree {score : Finset J → ℝ} {good : Finset J → Prop}
    {r : ℝ} {m : ℕ} (hm : 0 < m) (hr : 0 ≤ r)
    (hs : ∀ T, 0 ≤ score T)
    (step : ∀ T : Finset J, T.Nonempty → ¬ good T →
      ∃ S ⊆ T, score S + score (T \ S) + r * T.card ≤ score T)
    (k : ℕ) (I : Finset J) (bad : ∀ T ⊆ I, m ≤ T.card → ¬ good T) :
    (k : ℝ) * r * (I.card - (2:ℝ) ^ k * m) ≤ score I := by
  induction k generalizing I with
  | zero => simpa using hs I
  | succ k ih =>
    by_cases hl : m ≤ I.card
    · obtain ⟨S,hS,hc⟩ := step I (card_pos.mp (hm.trans_le hl)) (bad I Subset.rfl hl)
      have h₁ := ih S (fun T ht => bad T (ht.trans hS))
      have h₂ := ih (I \ S) (fun T ht => bad T (ht.trans sdiff_subset))
      have e : ((I \ S).card : ℝ) + S.card = I.card := by
        exact_mod_cast card_sdiff_add_card_eq_card hS
      rw [Nat.cast_succ, pow_succ]
      rw [← e] at hc ⊢
      linarith only [hc,h₁,h₂,show 0 ≤ r * 2 ^ k * m by positivity]
    have ht : (I.card : ℝ) ≤ 2 ^ (k+1) * m :=
      (Nat.cast_le.mpr (le_of_not_ge hl)).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num)))
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ht)).trans (hs _)


variable {F : Type*}

def score (V : Finset F) (U : Finset ι) (a : F → J → ι → ℂ) (I : Finset J) : ℝ :=
  ∑ v ∈ V, scatter U (a v) I

theorem score_step (V : Finset F) {U : Finset ι} (hu : U.Nonempty)
    (a : F → J → ι → ℂ) {t : ℝ} (ht : 0 ≤ t) (I : Finset J) (hi : I.Nonempty)
    (bad : ¬ ∀ v ∈ V, Small U I (noise I (a v)) (t * I.card * U.card)) :
    ∃ S ⊆ I, score V U a S + score V U a (I \ S) +
      (t ^ 2 * U.card) * I.card ≤ score V U a I := by
  push Not at bad
  obtain ⟨w,hw,hbad⟩ := bad
  obtain ⟨S,hs,he⟩ := scatter_drop hu hi ht hbad
  refine ⟨S,hs,?_⟩
  unfold score
  rw [← sum_add_distrib]
  have eq : (t ^ 2 * U.card) * I.card =
      ∑ v ∈ V, if v = w then t ^ 2 * I.card * U.card else 0 := by simp [hw]; ring
  rw [eq, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  split_ifs with h
  · subst v
    exact he.le
  rw [add_zero]
  exact (le_add_of_nonneg_right (by positivity)).trans (scatter_partition U (a v) hs)

theorem extract_small (V : Finset F) {R t : ℝ} (ht : 0 < t) {m : ℕ} (hm : 0 < m) :
    ∃ N : ℕ, ∀ {X Y : Type} (U : Finset X) (I : Finset Y) (a : F → Y → X → ℂ),
      U.Nonempty → N ≤ I.card → (∀ v ∈ V, ∀ i ∈ I, ∀ x ∈ U, ‖a v i x‖ ≤ R) →
      ∃ T ⊆ I, m ≤ T.card ∧ ∀ v ∈ V, Small U T (noise T (a v)) (t * T.card * U.card) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2 * V.card * R ^ 2 / t ^ 2)
  rw [div_lt_iff₀ (by positivity)] at hk
  refine ⟨2 * 2 ^ k * m,?_⟩
  intro X Y U I a hU hI ha
  by_contra! bad
  have low := tree (score := score V U a)
    (good := fun T => ∀ v ∈ V, Small U T (noise T (a v)) (t * T.card * U.card))
    hm (by positivity : 0 ≤ t ^ 2 * U.card)
    (by intro T; unfold score scatter; positivity)
    (score_step V hU a ht.le) k I (by
      intro T hti htm h
      obtain ⟨v,hv,hb⟩ := bad T hti htm
      exact hb (h v hv))
  have up : score V U a I ≤ V.card * (U.card * (I.card * R ^ 2)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun v hv => scatter_bound (ha v hv)
  have hp : (0 : ℝ) < I.card := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hI)
  have hq : (0 : ℝ) < U.card := Nat.cast_pos.mpr (card_pos.mpr hU)
  have big : (2 : ℝ) * 2 ^ k * m ≤ I.card := by exact_mod_cast hI
  have h' : (I.card : ℝ) / 2 ≤ I.card - 2 ^ k * m := by linarith
  have hh := (mul_le_mul_of_nonneg_left h' (by positivity :
    0 ≤ (k : ℝ) * (t ^ 2 * U.card))).trans (low.trans up)
  linarith only [hh, mul_lt_mul_of_pos_right hk (mul_pos hp hq)]

/-- One subfamily works simultaneously for all chosen features. The length
threshold depends on the bounds and tolerances, independently of U and J. -/
theorem extract (V : Finset F) {R ε : ℝ} (hR : 0 < R) (he : 0 < ε)
    {m : ℕ} (hm : 0 < m) :
    ∃ N : ℕ, ∀ {X Y : Type} (U : Finset X) (I : Finset Y) (a : F → Y → X → ℂ),
      U.Nonempty → N ≤ I.card → (∀ v ∈ V, ∀ i ∈ I, ∀ x ∈ U, ‖a v i x‖ ≤ R) →
      ∃ T ⊆ I, m ≤ T.card ∧ ∀ v ∈ V,
        mass U T (noise T (a v)) ≤ ε * T.card * (U.card : ℝ) ^ 2 := by
  obtain ⟨N,hn⟩ := extract_small (R := R) V
    (show 0 < ε / (8 * R) by positivity) hm
  refine ⟨N,?_⟩
  intro X Y U I a hU hI ha
  obtain ⟨T,hs,hm',ht⟩ := hn U I a hU hI ha
  refine ⟨T,hs,hm',fun v hv => ?_⟩
  have bound (i : Y) (hi : i ∈ T) (x : X) (hx : x ∈ U) : ‖noise T (a v) i x‖ ≤ 2 * R :=
    noise_norm hR.le (fun j hj => ha v hv j (hs hj) x hx) i hi
  refine ((ht v hv).gram_mass (by positivity) bound).trans (le_of_eq ?_)
  field_simp
  ring

end
end Erdos657.Packing
