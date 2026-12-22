import RichJoined

/-!
# A common exceptional set for small uncovered populations

Among all subfamilies of the same bounded list, discard the uncovered
sites whenever their number meets the cutoff. A single powerset count
pays for the union, independently of how often any subfamily occurs.
-/

namespace Erdos657.Lower.LocalSites
open Finset
open scoped Classical

theorem discard_subfamilies {α : Type} [DecidableEq α] (S : Finset α)
    (I : Finset (Finset α)) {B N J H : ℕ} (b : I.card ≤ N)
    (budget : 2^N*B*H ≤ J) (pos : 0 < J) :
    ∃ E ⊆ S, E.card * H ≤ S.card ∧
      ∀ F ⊆ I, (S \ F.biUnion id).card * J ≤ B * S.card →
        ∀ x ∈ S, x ∉ E → ∃ A ∈ F, x ∈ A := by
  let missed (F : Finset (Finset α)) := S \ F.biUnion id
  let good := I.powerset.filter fun F => (missed F).card * J ≤ B * S.card
  let E := good.biUnion missed
  have ng : good.card ≤ 2^N := by
    refine (card_filter_le _ _).trans ?_
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) b
  have total : E.card * J ≤ 2^N * (B * S.card) := by
    refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
    rw [sum_mul]
    refine (sum_le_sum (fun F (h : F ∈ good) => (mem_filter.mp h).2)).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ng
  refine ⟨E,?_,?_,?_⟩
  · intro x hx
    obtain ⟨F,_,h⟩ := mem_biUnion.mp hx
    exact (mem_sdiff.mp h).1
  · apply Nat.le_of_mul_le_mul_right _ pos
    calc
      _ = E.card * J * H := by ring
      _ ≤ 2^N * (B * S.card) * H := Nat.mul_le_mul_right _ total
      _ = S.card * (2^N*B*H) := by ring
      _ ≤ S.card * J := Nat.mul_le_mul_left _ budget
  intro F hF small x hx he
  have hg : F ∈ good := mem_filter.mpr ⟨mem_powerset.mpr hF,small⟩
  have h : x ∈ F.biUnion id := by
    by_contra hn
    exact he (mem_biUnion.mpr ⟨F,hg,mem_sdiff.mpr ⟨hx,hn⟩⟩)
  exact mem_biUnion.mp h

#print axioms discard_subfamilies

end Erdos657.Lower.LocalSites
