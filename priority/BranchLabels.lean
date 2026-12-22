import RichJoined

/-!
# Common branch labels for pinned rows

Large fibers in any pinned row land in a single bounded family of labels.
The proof counts the corresponding fibers in the common distance set.
A second counting lemma selects a large subfamily with a fixed label.
-/
namespace Erdos657.Lower.LocalSites
open Finset
open scoped Classical WithZero

theorem branch_rich {α β : Type} (P : Finset α) (D : Finset β)
    (label : α → α → β) (q : β → ℤᵐ⁰) {C J : ℕ} (hn : 0 < P.card)
    (hd : D.card ≤ C*P.card) (hl : ∀ x ∈ P, ∀ y ∈ P, label x y ∈ D)
    (hi : ∀ x ∈ P, Set.InjOn (label x) P) :
    ∃ S : Finset ℤᵐ⁰, S.card ≤ C*J ∧ ∀ x ∈ P, ∀ t,
      P.card ≤ (P.filter fun y => q (label x y) = t).card * J → t ∈ S := by
  let F := fun t => D.filter fun b => q b = t
  let S := (D.image q).filter fun t => P.card ≤ (F t).card * J
  refine ⟨S,?_,?_⟩
  · have upper : (∑ t ∈ S, (F t).card) ≤ D.card := by
      unfold F
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le _ _
    apply Nat.le_of_mul_le_mul_right _ hn
    calc
      _ = ∑ _t ∈ S, P.card := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ t ∈ S, (F t).card * J := sum_le_sum fun _ ht => (mem_filter.mp ht).2
      _ = (∑ t ∈ S, (F t).card) * J := (sum_mul _ _ _).symm
      _ ≤ C * P.card * J := Nat.mul_le_mul_right _ (upper.trans hd)
      _ = _ := by ring
  intro x hx t h
  have ht : (P.filter fun y => q (label x y) = t).card ≤ (F t).card := by
    apply card_le_card_of_injOn (label x)
    · intro y hy
      obtain ⟨hy,e⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hl x hx y hy,e⟩
    intro y hy z hz e
    exact hi x hx (mem_filter.mp hy).1 (mem_filter.mp hz).1 e
  have h' := h.trans (Nat.mul_le_mul_right J ht)
  refine mem_filter.mpr ⟨?_,h'⟩
  obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_mul_pos_right (hn.trans_le h'))
  exact mem_image.mpr ⟨b,mem_filter.mp hb⟩

theorem branch_fibre {α β : Type} (A : Finset α) (S : Finset β) (f : α → β)
    {n d B : ℕ} (hA : n ≤ A.card * d) (hn : 0 < n) (hb : S.card ≤ B)
    (hf : ∀ x ∈ A, f x ∈ S) :
    ∃ t ∈ S, n ≤ (A.filter fun x => f x = t).card * (d*B) := by
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_mul_pos_right (hn.trans_le hA))
  let F := fun t => (A.filter fun y => f y = t).card
  obtain ⟨t,ht,ht'⟩ := exists_max_image S F ⟨f x,hf x hx⟩
  refine ⟨t,ht,?_⟩
  have upper : A.card ≤ B * F t := by
    have hm : Set.MapsTo f (A : Set α) S := fun _ h => hf _ h
    calc
      A.card = ∑ s ∈ S, F s := card_eq_sum_card_fiberwise hm
      _ ≤ ∑ _s ∈ S, F t := sum_le_sum ht'
      _ = S.card * F t := by rw [sum_const,smul_eq_mul]
      _ ≤ B * F t := Nat.mul_le_mul_right _ hb
  refine (hA.trans (Nat.mul_le_mul_right d upper)).trans_eq ?_
  change B * F t * d = F t * (d*B)
  ring

#print axioms branch_rich
#print axioms branch_fibre

end Erdos657.Lower.LocalSites
