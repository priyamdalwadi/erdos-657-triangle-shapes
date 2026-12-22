import FiniteTools
import Erdos657.Mixed

/-!
# Finite mixed-distance estimate from the checked prior source

The inputs used here are ThVerg's two-circle intersection lemma, the
crossed-match bound `Nr.Cr.Cs.Rt`, and the elementary size bound for its line
set. No theorem about eventual distance growth is used.
-/

namespace Erdos657.Finite

open Finset Incidence Nr.Cr.Cs

theorem twoCircles : TwoCircles := by
  intro S c d r hcd h
  exact Nr.Sw.Circle.tP (u := (c,r)) (v := (d,r))
    (fun e => hcd (congrArg Prod.fst e)) h

theorem crossedCount : CrossedCount := by
  intro A B D b N hB hn hc
  have q := Nr.Cr.Cs.na A B
  have h := Nr.Cr.Cs.Rt (P := A) (B := B) (D := D) (b := b) (N := N)
    hB hn (q.trans hc)
  have eq (r : ℝ) (hr : r ∈ D) : RW (ed A B D) r = links A B r := by
    ext p
    constructor
    · intro hp
      obtain ⟨hmem, he⟩ := mem_filter.mp hp
      obtain ⟨hpair, hne, _⟩ := mem_filter.mp hmem
      exact mem_filter.mpr ⟨hpair, hne, he⟩
    · intro hp
      obtain ⟨hpair, hne, he⟩ := mem_filter.mp hp
      have hd : ‖p.1 - p.2‖ ∈ D := by rw [he]; exact hr
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hpair,hne,hd⟩,he⟩
  have cnt : (pq (ed A B D) D).card = ∑ r ∈ D, (links A B r).card ^ 2 := by
    unfold pq
    rw [card_biUnion]
    · apply sum_congr rfl
      intro r hr
      rw [eq r hr, card_product, sq]
    · intro r _ s _ hne
      apply disjoint_left.mpr
      intro p hp hp'
      exact hne ((mem_filter.mp (mem_product.mp hp).1).2.symm.trans
        (mem_filter.mp (mem_product.mp hp').1).2)
  rw [← cnt]
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ q)))

theorem mixed_input : Lower.MixedInput :=
  Lower.mixed_of_crossed twoCircles crossedCount

#print axioms twoCircles
#print axioms crossedCount
#print axioms mixed_input

end Erdos657.Finite
