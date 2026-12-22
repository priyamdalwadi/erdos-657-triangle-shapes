import DriveNextAction

/-!
# Algebraicity over sampled distances

The chosen labels control the entire rescaled coordinate field after a
single diagonal normalization. No bound on its algebraic degree is assumed.
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}


def FiniteChart (U : Finset ι) (X : ι → Vec) (K : Subfield ℂ) (q : ℂ) : Prop :=
  ∃ a b : ℂ, a * b = q ∧ ∃ F : IntermediateField K ℂ, FiniteDimensional K F ∧
    (∀ i ∈ U, a * (X i).1 ∈ F ∧ b * (X i).2 ∈ F) ∧
    ∀ i ∈ U, ∀ j ∈ U, q * distSq (X i) (X j) ∈ F

theorem finite_chart {S : Finset Λ} (hn : U.Nonempty) (hx : Core.Normalized U R X)
    (test : ExactProbes U d X S)
    (same : ∀ i ∈ U, ∀ j ∈ U, ∀ k ∈ U, ∀ l ∈ U, d i j = d k l →
      distSq (X i) (X j) = distSq (X k) (X l))
    (K : Subfield ℂ) (q : ℂ) (hq : q ≠ 0)
    (anchor : ∀ i ∈ U, ∀ j ∈ U, d i j ∈ S → q * distSq (X i) (X j) ∈ K) :
    FiniteChart U X K q := by
  obtain ⟨o,ho,nonzero⟩ : ∃ o ∈ U, (X o).1 ≠ 0 := by
    by_contra! bad
    have h : (0:ℝ) < U.card := Nat.cast_pos.mpr (card_pos.mpr hn)
    rw [← hx.2.2.1,sum_eq_zero (fun i hi => by simp [bad i hi])] at h
    exact (lt_irrefl _ h)
  let a := (X o).1⁻¹
  let b := (X o).1 * q
  have ha : a ≠ 0 := inv_ne_zero nonzero
  have hb : b ≠ 0 := mul_ne_zero nonzero hq
  have ab : a * b = q := inv_mul_cancel_left₀ nonzero q
  let T := U.image (fun i => a * (X i).1) ∪ U.image (fun i => b * (X i).2)
  let F := IntermediateField.adjoin K (T : Set ℂ)
  have h₁ (i) (hi : i ∈ U) : a * (X i).1 ∈ F := IntermediateField.subset_adjoin K _
    (mem_union.mpr (.inl (mem_image.mpr ⟨i,hi,rfl⟩)))
  have h₂ (i) (hi : i ∈ U) : b * (X i).2 ∈ F := IntermediateField.subset_adjoin K _
    (mem_union.mpr (.inr (mem_image.mpr ⟨i,hi,rfl⟩)))
  refine ⟨a,b,ab,F,?_,fun i hi => ⟨h₁ i hi,h₂ i hi⟩,?_⟩
  · apply finite_of_generator_test K T
    intro δ
    let Y : ι → F × F := fun i =>
      if hi : i ∈ U then (⟨_, h₁ i hi⟩,⟨_, h₂ i hi⟩) else 0
    have y₁ (i) (hi : i ∈ U) : F.val (Y i).1 = a * (X i).1 := by
      rw [show Y i = _ from dite_eq_left hi]
      rfl
    have y₂ (i) (hi : i ∈ U) : F.val (Y i).2 = b * (X i).2 := by
      rw [show Y i = _ from dite_eq_left hi]
      rfl
    have kill := coordinates_vanish F.val δ ⟨hx.1,hx.2.1⟩ test same ha hb
      (by rw [ab]; exact anchor) ho (inv_mul_cancel₀ nonzero) Y y₁ y₂
    intro z hz
    rcases mem_union.mp hz with h | h
    · obtain ⟨i,hi,eq⟩ := mem_image.mp h
      have e : (Y i).1 = z := Subtype.ext ((y₁ i hi).trans eq)
      rw [← e]
      exact (kill i hi).1
    · obtain ⟨i,hi,eq⟩ := mem_image.mp h
      have e : (Y i).2 = z := Subtype.ext ((y₂ i hi).trans eq)
      rw [← e]
      exact (kill i hi).2
  intro i hi j hj
  have h := F.mul_mem (F.sub_mem (h₁ _ hi) (h₁ _ hj)) (F.sub_mem (h₂ _ hi) (h₂ _ hj))
  rw [← ab,distSq,show a * b * (((X i).1 - (X j).1) * ((X i).2 - (X j).2)) =
    (a * (X i).1 - a * (X j).1) * (b * (X i).2 - b * (X j).2) by ring]
  exact h

#print axioms finite_chart
end Erdos657.Velocity.Flux
