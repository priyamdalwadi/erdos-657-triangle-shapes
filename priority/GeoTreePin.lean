import GeoTreeWeights
import IslandForceBinPin

/-!
# A real pinned coordinate witnessing almost all weighted target gaps

The scalar is the same pinned product used in the true length tests.
Only one direction and one anchor are selected for the entire family.
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset Erdos657.Lower Erdos657.Geometry.IslandForce
open scoped Classical

variable {K : Subfield ℝ} {O V : Finset (Plane K)}
  {X Y : Plane K → ℂ} {u v : ℂ} {δ R : ℝ} {tol : Plane K → ℝ} {m : ℕ}

theorem Transverse.pinned_detect {ι : Type} (t : Transverse O V X Y u v δ R tol)
    (hm : 0 < m) (ho : m ≤ O.card)
    (I : Finset ι) (l r : ι → Plane K) (μ : ι → ℝ)
    (nn : ∀ i ∈ I, 0 ≤ μ i) (pairs : ∀ i ∈ I, l i ∈ V ∧ r i ∈ V ∧
      0 < IslandForce.span X Y (l i) (r i)) :
    ∃ o ∈ O, ∃ ω : ℂ, ‖ω‖ ≤ 1 ∧ ∃ B ⊆ I, (m:ℝ) * (∑ i ∈ B, μ i) ≤ 2*(∑ i ∈ I, μ i) ∧
      ∀ i ∈ I, i ∉ B →
        tol o * IslandForce.span X Y (l i) (r i) <
          lossFactor m * |Bin.pin X Y (X o) (Y o) ω (r i)-Bin.pin X Y (X o) (Y o) ω (l i)| := by
  obtain ⟨o,h,B,s,cost,pass⟩ := t.detect (card_pos.mp (hm.trans_le ho)) I l r μ nn pairs
  let f (i : ι) := signal X Y o (l i) (r i)
  obtain ⟨ω,unit,C,sc,bound,test⟩ := weighted_projection hm I f μ nn
  refine ⟨o,h,ω,unit,B ∪ C,union_subset s sc,?_,?_⟩
  · have l : (∑ i ∈ B ∪ C, μ i) + (∑ i ∈ B ∩ C, μ i) = (∑ i ∈ B, μ i)+(∑ i ∈ C, μ i) := sum_union_inter
    have d : 0 ≤ ∑ i ∈ B ∩ C, μ i := sum_nonneg fun _ hi => nn _ (s (mem_inter.mp hi).1)
    have c := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ho)
      (sum_nonneg fun i hi => nn _ (s hi))).trans cost
    have add : ∑ i ∈ B ∪ C, μ i ≤ (∑ i ∈ B, μ i)+(∑ i ∈ C, μ i) := by
      linarith only [l,d]
    exact (mul_le_mul_of_nonneg_left add (Nat.cast_nonneg m)).trans
      (by rw [mul_add,two_mul]; exact add_le_add c bound)
  intro i hi ne
  have a := pass i hi (fun x => ne (mem_union_left _ x)) o
  simp only [IslandForce.span,sub_self,norm_zero,add_zero,sub_zero] at a
  have b := test i hi (fun x => ne (mem_union_right _ x))
  have eq : (ω*f i).re =
      Bin.pin X Y (X o) (Y o) ω (r i) - Bin.pin X Y (X o) (Y o) ω (l i) := by
    unfold Bin.pin
    rw [← Complex.sub_re]
    congr 1
    unfold f signal crossValue
    ring
  rw [eq] at b
  exact a.trans_le b

#print axioms Transverse.pinned_detect
end Erdos657.Geometry.Tree
