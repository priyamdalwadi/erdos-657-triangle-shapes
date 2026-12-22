import RichAgreement

/-!
# Equal-length comparisons of marked edges

Length fibers supply a lower bound for the number of ordered
comparisons. We may reverse the second edge independently.
An estimate for successes in a single order then bounds all but
the comparisons failing in both orders.
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {E : Finset (Plane K × Plane K)}
  {F : Finset (Quad K)} {p : Quad K}

def couples (E : Finset (Plane K × Plane K)) :=
  (E ×ˢ E).filter fun p => len p.1 = len p.2

theorem couples_sub (he : E ⊆ P ×ˢ P) : couples E ⊆ cycles P P :=
  filter_subset_filter _ (product_subset_product he he)

theorem couples_lower (he : E ⊆ P ×ˢ P) (ne : ∀ e ∈ E, e.1 ≠ e.2) :
    E.card^2 ≤ (distances P).card * (couples E).card := by
  let D := distances P
  let f d := E.filter fun e => len e = d
  have ht : Set.MapsTo len (E : Set (Plane K × Plane K)) D := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp (he h)
    exact mem_erase.mpr ⟨gap_nonzero (gap_mem hx hy (ne _ h)),
      mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,rfl⟩⟩
  have hi : (∑ d ∈ D, (f d).card ^ 2) ≤ (couples E).card := by
    have e : (∑ d ∈ D, (f d).card ^ 2) = (D.biUnion fun d => f d ×ˢ f d).card := by
      rw [card_biUnion]
      · simp only [card_product,sq]
      intro x _ y _ hxy
      refine disjoint_left.mpr fun p hx hy => hxy ?_
      exact (mem_filter.mp (mem_product.mp hx).1).2.symm.trans
        (mem_filter.mp (mem_product.mp hy).1).2
    rw [e]
    apply card_le_card
    intro p hp
    obtain ⟨d,_,hd⟩ := mem_biUnion.mp hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hd
    obtain ⟨hx,hx'⟩ := mem_filter.mp h₁
    obtain ⟨hy,hy'⟩ := mem_filter.mp h₂
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hx'.trans hy'.symm⟩
  have cs := sum_mul_sq_le_sq_mul_sq D (fun _ => (1 : ℕ)) (fun d => (f d).card)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at cs
  rw [card_eq_sum_card_fiberwise ht]
  exact cs.trans (Nat.mul_le_mul_left _ hi)

def rev (p : Quad K) : Quad K := (p.1,p.2.swap)

@[simp] theorem rev_rev (p : Quad K) : rev (rev p) = p := rfl

theorem couples_rev (hs : ∀ e ∈ E, e.swap ∈ E) (hp : p ∈ couples E) :
    rev p ∈ couples E := by
  obtain ⟨hm,hl⟩ := mem_filter.mp hp
  obtain ⟨hx,hy⟩ := mem_product.mp hm
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hx,hs _ hy⟩,hl.trans ?_⟩
  simp only [rev,len,Prod.fst_swap,Prod.snd_swap,Heron.sq,Prod.fst_sub,Prod.snd_sub]
  ring

/-- Counting the two possible orders uses just the involution. -/
theorem couples_split (E : Finset (Plane K × Plane K)) (F : Finset (Quad K)) :
    (couples E).card ≤ 2*F.card +
      ((couples E).filter fun p => p ∉ F ∧ rev p ∉ F).card := by
  let Z := (couples E).filter fun p => p ∉ F ∧ rev p ∉ F
  have cover : couples E ⊆ (F ∪ F.image rev) ∪ Z := by
    intro p hp
    by_cases h : p ∈ F
    · exact mem_union_left _ (mem_union_left _ h)
    by_cases h' : rev p ∈ F
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨rev p,h',rev_rev p⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hp,h,h'⟩)
  have hu : (F ∪ F.image rev).card ≤ F.card + F.card :=
    (card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)
  rw [two_mul]
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add hu le_rfl))

theorem couples_dichotomy (hs : ∀ e ∈ E, e.swap ∈ E) (hf : F ⊆ couples E) :
    (couples E).card ≤ 2*F.card +
      ((couples E).filter fun p => p ∉ F ∧ rev p ∉ F).card := by
  have hrev : F.image rev ⊆ couples E := image_subset_iff.mpr fun _ hp => couples_rev hs (hf hp)
  have hsub : F ∪ F.image rev ⊆ couples E := union_subset hf hrev
  have hfail : (couples E).filter (fun p => p ∉ F ∧ rev p ∉ F) =
      couples E \ (F ∪ F.image rev) := by
    ext p
    have h : p ∈ F.image rev ↔ rev p ∈ F := by
      constructor
      · intro hp
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
        rwa [rev_rev]
      · exact fun h => mem_image.mpr ⟨_,h,rev_rev p⟩
    simp only [mem_filter,mem_sdiff,mem_union,h,not_or]
  rw [hfail,two_mul]
  have hu : (F ∪ F.image rev).card ≤ F.card + F.card :=
    (card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)
  exact (card_sdiff_add_card_eq_card hsub).ge.trans
    ((add_comm _ _).le.trans (Nat.add_le_add hu le_rfl))

#print axioms couples_lower
#print axioms couples_sub
#print axioms couples_rev
#print axioms couples_split
#print axioms couples_dichotomy

end Erdos657.Geometry
