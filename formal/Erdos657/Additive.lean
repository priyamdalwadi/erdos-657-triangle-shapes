import Erdos657.Subadditivity
import Mathlib.Combinatorics.Additive.Energy

/-!
# Additive energy and collisions

We convert the quantitative single-set energy estimate from the lower-bound
argument into the two-set collision input in the entropy calculation.
-/

namespace Erdos657.Lower

noncomputable section

open Finset Real Filter Erdos657.Reduction

section Correlation

variable {α β γ : Type*} [DecidableEq γ]

private theorem count_filter {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by simp

private theorem common_fibres {S : Finset α} (T : Finset β) {D : Finset γ}
    {f : α → γ} (g : β → γ) (h : ∀ x ∈ S, f x ∈ D) :
    (∑ z ∈ D, (S.filter fun x => f x = z).card * (T.filter fun y => g y = z).card) =
      ((S ×ˢ T).filter fun p => f p.1 = g p.2).card := by
  calc
    _ = ∑ x ∈ S, (T.filter fun y => g y = f x).card := by
      rw [← sum_fiberwise_of_maps_to' h (fun z => (T.filter fun y => g y = z).card)]
      simp only [sum_const, smul_eq_mul]
    _ = _ := by
      rw [count_filter (S ×ˢ T), sum_product]
      apply sum_congr rfl
      intro x _
      rw [count_filter T]
      simp [eq_comm]

end Correlation

section Energy

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def diffCount (U V : Finset G) (z : G) : ℕ :=
  ((U ×ˢ V).filter fun p => p.1 - p.2 = z).card

theorem mixed_energy {U D : Finset G} (V : Finset G)
    (h : ∀ p ∈ U ×ˢ U, p.1 - p.2 ∈ D) :
    addEnergy U V = ∑ z ∈ D, diffCount U U z * diffCount V V z := by
  unfold diffCount addEnergy
  rw [common_fibres (V ×ˢ V) (fun p => p.1 - p.2) h]
  apply card_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))
  rintro ⟨⟨x,y⟩,a,b⟩
  simp only [mem_filter, mem_product, Equiv.prodCongr_apply, sub_eq_sub_iff_add_eq_add]
  simp [and_comm, add_comm]

theorem energy_diff_sq {U V D : Finset G}
    (h : ∀ p ∈ U ×ˢ V, p.1 - p.2 ∈ D) :
    addEnergy U V = ∑ z ∈ D, diffCount U V z ^ 2 := by
  simp only [sq, diffCount]
  rw [common_fibres (U ×ˢ V) (fun p => p.1 - p.2) h]
  unfold addEnergy
  apply card_equiv ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
    (Equiv.prodProdProdComm _ _ _ _))
  rintro ⟨⟨x,y⟩,a,b⟩
  simp only [mem_filter, mem_product, Equiv.prodCongr_apply, Equiv.trans_apply, Equiv.prodProdProdComm_apply,
    sub_eq_sub_iff_add_eq_add]
  simp [and_comm, and_left_comm, and_assoc]

/-- Cauchy–Schwarz in the common difference variable. -/
theorem mixed_energy_sq (U V : Finset G) :
    addEnergy U V ^ 2 ≤ addEnergy U U * addEnergy V V := by
  let D := ((U ×ˢ U).image fun p => p.1 - p.2) ∪ ((V ×ˢ V).image fun p => p.1 - p.2)
  have hu : ∀ p ∈ U ×ˢ U, p.1 - p.2 ∈ D :=
    fun p hp => mem_union_left _ (mem_image_of_mem _ hp)
  have hv : ∀ p ∈ V ×ˢ V, p.1 - p.2 ∈ D :=
    fun p hp => mem_union_right _ (mem_image_of_mem _ hp)
  rw [mixed_energy V hu, energy_diff_sq hu, energy_diff_sq hv]
  exact sum_mul_sq_le_sq_mul_sq D (diffCount U U) (diffCount V V)

end Energy

section Probability

variable {K : Subfield ℝ} {U V P : Finset (Plane K)}

theorem collision_eq (U V : Finset (Plane K)) :
    collisionProb U V = (addEnergy U V : ℝ) / ((U.card : ℝ) * V.card) ^ 2 := by
  have h : ∀ p ∈ U ×ˢ V, p.1 - p.2 ∈ gaps U V := fun p hp => mem_image_of_mem _ hp
  rw [energy_diff_sq h]
  simp only [collisionProb, gapProb, div_pow, card_product, Nat.cast_mul, ← sum_div,
    Nat.cast_sum, Nat.cast_pow, diffCount]

/-- Distinct endpoints of a three-term progression have the same distance
from the midpoint, even if the configuration contains other collinear points. -/
def NoProgression (U : Finset (Plane K)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x + z = y + y → x = z

theorem no_progression (hp : Proper P) (hu : U ⊆ P) : NoProgression U := by
  intro x hx y hy z hz h
  by_cases h₁ : y = x
  · subst y
    exact (add_left_cancel h).symm
  by_cases h₂ : y = z
  · subst y
    exact add_right_cancel h
  apply hp y (hu hy) x (hu hx) z (hu hz) h₁ h₂
  have he : x - y = y - z := sub_eq_sub_iff_add_eq_add.mpr h
  rw [he, ← neg_sub z y]
  simp [Heron.sq]
  ring

theorem collision_of_energy {G : ℝ} (hu : U.Nonempty) (hv : V.Nonempty)
    (eu : (addEnergy U U : ℝ) ≤ (U.card : ℝ) ^ 3 * exp (-G))
    (ev : (addEnergy V V : ℝ) ≤ (V.card : ℝ) ^ 3 * exp (-G)) :
    collisionProb U V ≤ exp (-((log U.card + log V.card) / 2 + G)) := by
  have hu' : 0 < (U.card : ℝ) := by exact_mod_cast card_pos.mpr hu
  have hv' : 0 < (V.card : ℝ) := by exact_mod_cast card_pos.mpr hv
  have h : (addEnergy U V : ℝ) ^ 2 ≤ (addEnergy U U : ℝ) * (addEnergy V V : ℝ) := by
    exact_mod_cast mixed_energy_sq U V
  rw [collision_eq]
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [div_pow, div_le_iff₀ (by positivity)]
  refine (h.trans (mul_le_mul eu ev (by positivity) (by positivity))).trans_eq ?_
  have he : exp (-((log U.card + log V.card) / 2 + G)) ^ 2 =
      exp (-G) ^ 2 / ((U.card : ℝ) * V.card) := by
    rw [sq, ← exp_add, show -((log U.card + log V.card) / 2 + G) +
      -((log U.card + log V.card) / 2 + G) = -G + -G - (log U.card + log V.card) by ring,
      exp_sub, exp_add, exp_add, exp_log hu', exp_log hv', sq]
  rw [he]
  field_simp

theorem scaled_gain {c N M : ℝ} (hc : 0 < c) (hN : 0 < N)
    (hm : 1 < M) (hsmall : N / 100 < M) (hle : M ≤ N) :
    gain (c / 100) N ≤ gain c M := by
  have hM := zero_lt_one.trans hm
  have hpow : N ^ (1 / 200 : ℝ) ≤ 100 * M ^ (1 / 200 : ℝ) := by
    calc
      _ ≤ ((100 : ℝ) * M) ^ (1 / 200 : ℝ) :=
        rpow_le_rpow hN.le (by linarith) (by norm_num)
      _ = (100 : ℝ) ^ (1 / 200 : ℝ) * M ^ (1 / 200 : ℝ) := mul_rpow (by norm_num) hM.le
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact rpow_le_self_of_one_le (by norm_num) (by norm_num)
  unfold gain
  apply div_le_div₀ (by positivity) _ (log_pos hm) (log_le_log hM hle)
  linarith only [mul_le_mul_of_nonneg_left hpow hc.le]

/-- Quantitative additive energy estimate for a single progression-free set,
without field degree, shape, or distinct-distance hypotheses. -/
def ProgressionEnergy : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ K : Subfield ℝ, ∀ U : Finset (Plane K),
    m₀ ≤ U.card → NoProgression U →
      (addEnergy U U : ℝ) ≤ (U.card : ℝ) ^ 3 * exp (-gain c (log U.card))

theorem energy_of_progression (h : ProgressionEnergy) : EnergyInput := by
  intro C b
  obtain ⟨c,hc,m₀,energy⟩ := h
  have growth : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n₀, hn⟩ := eventually_atTop.1
    (growth.eventually_ge_atTop (100 * (1 + (m₀ : ℝ))))
  refine ⟨c / 100, by positivity, n₀, ?_⟩
  intro K _ P hP hp _
  dsimp only
  intro U hu V hv hU hV
  have hN := hn P.card hP
  have hn' : 0 < log P.card := by linarith
  have bound : ∀ W ⊆ P, log P.card / 100 < log W.card →
      W.Nonempty ∧ (addEnergy W W : ℝ) ≤ (W.card : ℝ) ^ 3 *
        exp (-gain (c / 100) (log P.card)) := by
    intro W hw hW
    have hM : 1 < log W.card := by linarith
    have hne : W.Nonempty := by
      by_contra! he
      norm_num [he] at hM
    have hpos : 0 < (W.card : ℝ) := by exact_mod_cast card_pos.mpr hne
    have hsize : m₀ ≤ W.card := by
      apply (Nat.cast_le (α := ℝ)).mp
      linarith only [hN, hW, log_le_sub_one_of_pos hpos]
    refine ⟨hne, (energy K W hsize (no_progression hp hw)).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
      (scaled_gain hc hn' hM hW (log_le_log hpos (Nat.cast_le.mpr (card_le_card hw))))))
      (by positivity)
  obtain ⟨u,eu⟩ := bound U hu hU
  obtain ⟨v,ev⟩ := bound V hv hV
  exact collision_of_energy u v eu ev

theorem many_shapes_of_progression (pair : PairInput) (energy : ProgressionEnergy)
    (recovery : RecoveryInput) : ManyShapes :=
  many_shapes_from_three pair (energy_of_progression energy) recovery

end Probability
end
end Erdos657.Lower
