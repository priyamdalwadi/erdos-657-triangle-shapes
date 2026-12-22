import RichJoined

/-!
# A finite bound for repeated colors along a branch

After the first N positions, every occurrence of a previously seen color
uses one of the repeat allowances at an index below N. Taking a further
block longer than the sum of these allowances forces a new color.
-/
namespace Erdos657.Lower.LocalSites
open Finset
open scoped Classical

theorem branch_colors (B : ℕ) (d : ℕ → ℕ) :
    ∃ L : ℕ, ∀ {α : Type} (S : Finset α), S.card ≤ B → ∀ f : ℕ → α,
      (∀ i < L, f i ∈ S) →
      (∀ i < L, ((Ico (i+1) L).filter fun j => f j = f i).card ≤ d i) → False := by
  induction B with
  | zero =>
    refine ⟨1, ?_⟩
    intro α S hS f hf _
    exact (card_pos.mpr ⟨_, hf 0 (by decide)⟩).not_ge hS
  | succ B ih =>
    obtain ⟨N,hN⟩ := ih
    let D := ∑ i ∈ range N, d i
    let L := N + D + 1
    have hn : N ≤ L := by unfold L; omega
    refine ⟨L, ?_⟩
    intro α S hS f hf hd
    have sub : (range N).image f ⊆ S := by
      intro c hc
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
      exact hf i ((mem_range.mp hi).trans_le hn)
    have full : (range N).image f = S := by
      apply eq_of_subset_of_card_le sub
      by_contra! hlt
      refine hN _ (show ((range N).image f).card ≤ B by omega) f
        (fun i hi => mem_image_of_mem _ (mem_range.mpr hi)) ?_
      intro i hi
      refine le_trans (card_le_card ?_) (hd i (hi.trans_le hn))
      intro j hj
      obtain ⟨hj,e⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp hj).1,
        (mem_Ico.mp hj).2.trans_le hn⟩,e⟩
    let repeats (i : ℕ) := (Ico (i+1) L).filter fun j => f j = f i
    have cover : Ico N L ⊆ (range N).biUnion repeats := by
      intro j hj
      obtain ⟨hlo,hhi⟩ := mem_Ico.mp hj
      have hc : f j ∈ (range N).image f := full.symm ▸ hf j hhi
      obtain ⟨i,hi,e⟩ := mem_image.mp hc
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr
        ⟨mem_Ico.mpr ⟨(mem_range.mp hi).trans_le hlo,hhi⟩,e.symm⟩⟩
    have h : (Ico N L).card ≤ D := (card_le_card cover).trans
      (card_biUnion_le.trans (sum_le_sum fun i hi => hd i ((mem_range.mp hi).trans_le hn)))
    rw [Nat.card_Ico] at h
    unfold L at h
    omega

end Erdos657.Lower.LocalSites
