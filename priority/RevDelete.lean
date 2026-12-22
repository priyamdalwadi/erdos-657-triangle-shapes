import RevSpin

/-!
# The cost of removing exceptional ordered matches

The first edge and either target point determine the comparison by
properness. Thus a discarded ordered pair costs at most the population
size in each of the two match slots, regardless of orientation.
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Nr Nr.Sw Nr.Sw.Mt Nr.Dv Nr.DG Nr.Cr Nr.Cr.Tr
open Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {K : Subfield ℝ} {P : Finset (Plane K)} {S : Finset (Quad K)}
  {E : Finset (ℂ × ℂ)}

private theorem label_rev (x y : Plane K) : lengthLabel x y = lengthLabel y x := by
  simp only [lengthLabel, Heron.sq, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem delete_first (hp : Proper P) (hs : S ⊆ cycles P P)
    (h : ∀ p ∈ S, (embed p.1.1,embed p.2.2) ∈ E) : S.card ≤ E.card * P.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun p => ((embed p.1.1,embed p.2.2),p.1.2))
  · intro p hP
    exact mem_product.mpr ⟨h p hP,(mem_product.mp (mem_product.mp (mem_filter.mp (hs hP)).1).1).2⟩
  rintro ⟨⟨x,y⟩,⟨w,z⟩⟩ h₁ ⟨⟨x',y'⟩,⟨w',z'⟩⟩ h₂ e
  simp only [Prod.mk.injEq,embed_injective.eq_iff] at e
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
  obtain ⟨a,r⟩ := mem_filter.mp (hs h₁)
  obtain ⟨b,s⟩ := mem_filter.mp (hs h₂)
  obtain ⟨hw,hz⟩ := mem_product.mp (mem_product.mp a).2
  have hw' := (mem_product.mp (mem_product.mp b).2).1
  have eq : w = w' := proper_label hp z hz hw hw'
    ((label_rev z w).trans ((r.symm.trans s).trans (label_rev w' z)))
  rw [eq]

private theorem delete_second (hp : Proper P) (hs : S ⊆ cycles P P)
    (h : ∀ p ∈ S, (embed p.1.2,embed p.2.1) ∈ E) : S.card ≤ E.card * P.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun p => ((embed p.1.2,embed p.2.1),p.1.1))
  · intro p hP
    exact mem_product.mpr ⟨h p hP,(mem_product.mp (mem_product.mp (mem_filter.mp (hs hP)).1).1).1⟩
  rintro ⟨⟨x,y⟩,⟨w,z⟩⟩ h₁ ⟨⟨x',y'⟩,⟨w',z'⟩⟩ h₂ e
  simp only [Prod.mk.injEq,embed_injective.eq_iff] at e
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
  obtain ⟨a,r⟩ := mem_filter.mp (hs h₁)
  obtain ⟨b,s⟩ := mem_filter.mp (hs h₂)
  obtain ⟨hw,hz⟩ := mem_product.mp (mem_product.mp a).2
  have hz' := (mem_product.mp (mem_product.mp b).2).2
  have eq : z = z' := proper_label hp w hw hz hz' (r.symm.trans s)
  rw [eq]

def surviving (S : Finset (Quad K)) (E : Finset (ℂ × ℂ)) :=
  S.filter fun p => (embed p.1.1,embed p.2.2) ∉ E ∧ (embed p.1.2,embed p.2.1) ∉ E

theorem survive_cost (hp : Proper P) (hs : S ⊆ cycles P P) (E : Finset (ℂ × ℂ)) :
    S.card ≤ (surviving S E).card + 2 * (E.card * P.card) := by
  let A := S.filter fun p => (embed p.1.1,embed p.2.2) ∈ E
  let B := S.filter fun p => (embed p.1.2,embed p.2.1) ∈ E
  have ha : A.card ≤ E.card * P.card :=
    delete_first hp ((filter_subset _ _).trans hs) (fun _ h => (mem_filter.mp h).2)
  have hb : B.card ≤ E.card * P.card :=
    delete_second hp ((filter_subset _ _).trans hs) (fun _ h => (mem_filter.mp h).2)
  have cover : S ⊆ surviving S E ∪ (A ∪ B) := by
    intro p h
    simp only [surviving, A, B, mem_union, mem_filter, h, true_and]
    tauto
  rw [two_mul]
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl
    ((card_union_le _ _).trans (Nat.add_le_add ha hb))))

end Erdos657.Geometry
