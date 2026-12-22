import AffineBound
import AffineChart

/-! # Large subsets of a putative counterexample avoid every affine chart -/

noncomputable section
namespace Erdos657.Affine
open Finset Erdos657.Core Heron Shapes Reduction
open scoped Pointwise Classical

def Avoids (P : Finset Point) (K : Subfield ℝ) (L : ℕ) : Prop :=
  ∀ S ⊆ P, P.card ≤ L*S.card → ¬ Areas S K

theorem avoids (C b L : ℕ) :
    ∃ n : ℕ, ∀ P : Finset Point, n ≤ P.card → Proper P →
    (distances P).card ≤ C*P.card → ∀ K : Subfield ℝ, DegreeAtMost K b → Avoids P K L := by
  obtain ⟨n,test⟩ := area_divergence (C*L) b
  refine ⟨L*n + 1,?_⟩
  intro P hn hp hd K hk S sub big a
  have hsize : n ≤ S.card := by
    by_contra! h
    have := Nat.mul_le_mul_left L h.le
    omega
  have hs : Proper S := fun x hx y hy z hz => hp x (sub hx) y (sub hy) z (sub hz)
  have less : distances S ⊆ distances P := erase_subset_erase _ (image_mono _ (product_subset_product sub sub))
  apply (test S hsize hs K hk a).not_ge
  rw [mul_assoc]
  exact (card_le_card less).trans (hd.trans (Nat.mul_le_mul_left _ big))

theorem off_line {S : Finset Point} {K : Subfield ℝ} (h : ¬ Areas S K)
    (o a : Point) (ha : a ≠ o) : ∃ b ∈ S, det (a-o) (b-o) ≠ 0 := by
  by_contra! zero
  have par (u : Point) (hu : u ∈ S-S) : det (a-o) u = 0 := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hu
    have hx' := zero x hx
    have hy' := zero y hy
    simp only [det,Prod.fst_sub,Prod.snd_sub] at hx' hy' ⊢
    linear_combination hx' - hy'
  apply h
  intro u hu v hv nz
  exfalso
  have h₁ := par u hu
  have h₂ := par v hv
  apply ha
  apply sub_eq_zero.mp
  apply Prod.ext
  · apply mul_right_cancel₀ nz
    change (a-o).1 * det u v = (0:ℝ) * det u v
    simp only [det] at h₁ h₂ ⊢
    linear_combination u.1*h₂ - v.1*h₁
  · apply mul_right_cancel₀ nz
    change (a-o).2 * det u v = (0:ℝ) * det u v
    simp only [det] at h₁ h₂ ⊢
    linear_combination u.2*h₂ - v.2*h₁

theorem second {S : Finset Point} {K : Subfield ℝ} (h : ¬ Areas S K) (o : Point) :
    ∃ a ∈ S, a ≠ o := by
  by_contra! same
  apply h
  intro u hu v _ nz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hu
  exact (nz (by simp [same x hx,same y hy,det])).elim

theorem affine_field (C b : ℕ) :
    ∃ n₀ : ℕ, ∀ P : Finset Point, n₀ ≤ P.card → Proper P →
    ∀ K : Subfield ℝ, DegreeAtMost K b → ∀ a c t : Point, det a c ≠ 0 →
    (∀ x ∈ P, proj a x + t.1 ∈ K ∧ proj c x + t.2 ∈ K) →
    C*P.card < (distances P).card := by
  obtain ⟨n,h⟩ := area_divergence C b
  exact ⟨n,fun P hn hp K hk _ _ _ nz hh =>
    h P hn hp K hk (chart_areas (chart_of_affine nz hh))⟩

#check affine_field
#print axioms affine_field
#print axioms avoids
end Erdos657.Affine
