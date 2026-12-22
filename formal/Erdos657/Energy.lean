import Erdos657.Repetitions

/-!
# Entropy gain from a collision bound

The remaining energy hypothesis is stated only for large subsets. For the
other pairs of root sets a bound on the largest atom suffices.
-/

namespace Erdos657.Lower

noncomputable section

open Finset Real Erdos657.Shapes Erdos657.Displacements Erdos657.Erasure Erdos657.Reduction

/-- Shannon entropy dominates the negative log collision probability. -/
theorem entropy_collision {α : Type*} {S : Finset α} {p : α → ℝ}
    (hp : ∀ i ∈ S, 0 < p i) (hm : ∑ i ∈ S, p i = 1)
    {B : ℝ} (hb : 0 < B) (collision : ∑ i ∈ S, p i ^ 2 ≤ B) :
    -log B ≤ entropy S p := by
  have budget : ∑ i ∈ S, p i ^ 2 / B ≤ 1 := by
    rw [← sum_div, div_le_iff₀ hb, one_mul]
    exact collision
  have h := prediction S p (fun i => p i ^ 2 / B) hp
    (fun i hi => div_pos (pow_pos (hp i hi) 2) hb) hm budget
  have cost : (∑ i ∈ S, p i * -log (p i ^ 2 / B)) = 2 * entropy S p + log B := by
    calc
      _ = ∑ i ∈ S, (2 * (p i * -log (p i)) + p i * log B) := by
        apply sum_congr rfl
        intro i hi
        rw [log_div (pow_ne_zero _ (hp i hi).ne') hb.ne', log_pow, Nat.cast_ofNat]
        ring
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← sum_mul, hm, one_mul]; rfl
  linarith only [h, cost]

variable {K : Subfield ℝ} {U V : Finset (Plane K)}

def gaps (U V : Finset (Plane K)) := (U ×ˢ V).image fun p => p.1 - p.2

def gapProb (U V : Finset (Plane K)) (z : Plane K) : ℝ :=
  ((U ×ˢ V).filter fun p => p.1 - p.2 = z).card / ((U ×ˢ V).card : ℝ)

def collisionProb (U V : Finset (Plane K)) : ℝ :=
  ∑ z ∈ gaps U V, gapProb U V z ^ 2

theorem gap_law (hu : U.Nonempty) (hv : V.Nonempty) :
    (∀ z ∈ gaps U V, 0 < gapProb U V z) ∧ ∑ z ∈ gaps U V, gapProb U V z = 1 := by
  have ht : (0 : ℝ) < (U ×ˢ V).card := by exact_mod_cast card_pos.mpr (hu.product hv)
  constructor
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    apply div_pos _ ht
    apply Nat.cast_pos.mpr
    exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩
  · have h := sum_fiberwise_of_maps_to (s := U ×ˢ V) (t := gaps U V)
      (g := fun p => p.1 - p.2) (fun i hi => mem_image_of_mem _ hi) (fun _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    unfold gapProb
    rw [← sum_div, h, div_self ht.ne']

theorem gap_baseline (hu : U.Nonempty) (hv : V.Nonempty) :
    (log U.card + log V.card) / 2 ≤ differenceEntropy U V := by
  have hu' : (0 : ℝ) < U.card := by exact_mod_cast card_pos.mpr hu
  have hv' : (0 : ℝ) < V.card := by exact_mod_cast card_pos.mpr hv
  obtain ⟨hp, hm⟩ := gap_law hu hv
  change _ ≤ entropy (gaps U V) (gapProb U V)
  unfold entropy
  calc
    _ = ∑ z ∈ gaps U V, gapProb U V z * ((log U.card + log V.card) / 2) := by
      rw [← sum_mul, hm, one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro z hz
      apply mul_le_mul_of_nonneg_left _ (hp z hz).le
      let S := (U ×ˢ V).filter fun p => p.1 - p.2 = z
      have h₁ : S.card ≤ U.card := by
        apply card_le_card_of_injOn Prod.fst (fun _ h => (mem_product.mp (mem_filter.mp h).1).1)
        rintro ⟨x,y⟩ h ⟨x',y'⟩ h' he
        change x = x' at he
        subst x'
        have hd := (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
        exact Prod.ext rfl (sub_right_inj.mp hd)
      have h₂ : S.card ≤ V.card := by
        apply card_le_card_of_injOn Prod.snd (fun _ h => (mem_product.mp (mem_filter.mp h).1).2)
        rintro ⟨x,y⟩ h ⟨x',y'⟩ h' he
        change y = y' at he
        subst y'
        have hd := (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
        exact Prod.ext (sub_left_inj.mp hd) rfl
      have hs : (0 : ℝ) < S.card := by
        obtain ⟨p, h, rfl⟩ := mem_image.mp hz
        exact Nat.cast_pos.mpr (card_pos.mpr ⟨p, mem_filter.mpr ⟨h, rfl⟩⟩)
      change _ ≤ -log ((S.card : ℝ) / (U ×ˢ V).card)
      rw [card_product, Nat.cast_mul, log_div hs.ne' (by positivity), log_mul hu'.ne' hv'.ne']
      linarith only [log_le_log hs (Nat.cast_le.mpr h₁), log_le_log hs (Nat.cast_le.mpr h₂)]

/-- A collision estimate is needed only when both log sizes exceed `t`. -/
theorem gap_gain (hu : U.Nonempty) (hv : V.Nonempty) {t G : ℝ}
    (energy : t < log U.card → t < log V.card →
      collisionProb U V ≤ exp (-((log U.card + log V.card) / 2 + G))) :
    (log U.card + log V.card) / 2 + G * large t (log U.card) * large t (log V.card) ≤
      differenceEntropy U V := by
  by_cases h₁ : t < log U.card
  · by_cases h₂ : t < log V.card
    · obtain ⟨hp, hm⟩ := gap_law hu hv
      have h := entropy_collision hp hm (exp_pos _) (energy h₁ h₂)
      rw [log_exp, neg_neg] at h
      simp only [large, if_pos h₁, if_pos h₂, mul_one]
      exact h
    · simpa [large, h₂] using gap_baseline hu hv
  · simpa [large, h₁] using gap_baseline hu hv

/-- Geometric two-output estimate for the concrete feasible-root means. -/
def PairInput : Prop :=
  ∀ C b : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∃ n₀ : ℕ,
    ∀ K : Subfield ℝ, DegreeAtMost K b → ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    let N := log P.card
    let d := excess P
    ∀ j < depth N, 2 * N + d j + d (j+1) ≤ 2 * N + 3 / 2 * d j + A * log N

/-- Collision bound on large subsets at the single threshold used here. -/
def EnergyInput : Prop :=
  ∀ C b : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
    ∀ K : Subfield ℝ, DegreeAtMost K b → ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    let N := log P.card
    ∀ U ⊆ P, ∀ V ⊆ P, N / 100 < log U.card → N / 100 < log V.card →
      collisionProb U V ≤ exp (-((log U.card + log V.card) / 2 + gain c N))

/-- The two-sample subadditivity inequality for independent stars. -/
def SubadditivityInput : Prop :=
  ∀ K : Subfield ℝ, ∀ P : Finset (Plane K), 6 ≤ P.card →
    let N := log P.card
    let k := depth N
    let w := weight P k
    ((k : ℝ) + 1) * N - meanLog P k + avg univ w (fun i => avg univ w (difference P k i))
      ≤ ((k : ℝ) + 1) * (N + excess P k)

theorem star_of_energy (pair : PairInput) (energy : EnergyInput)
    (subadd : SubadditivityInput) : StarInput := by
  intro C b
  obtain ⟨A, hA, n₁, h₁⟩ := pair C b
  obtain ⟨c, hc, n₂, h₂⟩ := energy C b
  refine ⟨A, c, hA, hc, 6 + n₁ + n₂, ?_⟩
  intro K hK P hp hproper hdist
  have h6 : 6 ≤ P.card := by omega
  refine ⟨h₁ K hK P (by omega) hproper hdist, ?_, subadd K P h6, repetition_correction h6⟩
  intro i j
  apply gap_gain (roots_nonempty P i) (roots_nonempty P j)
  exact h₂ K hK P (by omega) hproper hdist _ (filter_subset _ _) _ (filter_subset _ _)

theorem many_shapes_of_energy (pair : PairInput) (energy : EnergyInput)
    (subadd : SubadditivityInput) (recovery : RecoveryInput) : ManyShapes :=
  many_shapes (star_of_energy pair energy subadd) recovery

end
end Erdos657.Lower
