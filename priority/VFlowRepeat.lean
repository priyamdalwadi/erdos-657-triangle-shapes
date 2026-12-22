import VFlowQuartic

/-!
# A repeated distance with incompatible quartics
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Heron Polynomial
open scoped Classical

open Core
variable {S : Finset Point} {C : ℕ} {a b : Point → ℝ}

private theorem good_card (S : Finset Point) (a b : Point → ℝ) (inj : Set.InjOn b S) :
    S.card*S.card ≤
      ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ a p.1 ≠ b p.2).card + 2*S.card := by
  let U := S ×ˢ S
  let A := U.filter fun p => p.1 = p.2
  let B := U.filter fun p => a p.1 = b p.2
  let E := U.filter fun p => p.1 ≠ p.2 ∧ a p.1 ≠ b p.2
  have hA : A.card ≤ S.card := by
    apply card_le_card_of_injOn Prod.fst (fun _ h => (mem_product.mp (mem_filter.mp h).1).1)
    intro p hp q hq h
    exact Prod.ext h ((mem_filter.mp hp).2.symm.trans (h.trans (mem_filter.mp hq).2))
  have hB : B.card ≤ S.card := by
    apply card_le_card_of_injOn Prod.fst (fun _ h => (mem_product.mp (mem_filter.mp h).1).1)
    intro p hp q hq h
    obtain ⟨hp,ep⟩ := mem_filter.mp hp
    obtain ⟨hq,eq⟩ := mem_filter.mp hq
    exact Prod.ext h (inj (mem_product.mp hp).2 (mem_product.mp hq).2
      (ep.symm.trans ((congrArg a h).trans eq)))
  have sub : U ⊆ E ∪ (A ∪ B) := by
    intro p hp
    by_cases h : p.1 = p.2
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp,h⟩))
    by_cases e : a p.1 = b p.2
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp,e⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨hp,h,e⟩)
  rw [← card_product,two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add hA hB)) _))

theorem repeated_quartics (hp : Reduction.Proper S) (hd : (Shapes.distances S).card ≤ C*S.card)
    (hn : 32*C+2 < S.card) (ha : ∀ i ∈ S, 0 < a i) (hb : ∀ i ∈ S, 0 < b i)
    (ia : Set.InjOn a S) (ib : Set.InjOn b S) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, ∃ w ∈ S,
      d x y = d z w ∧ a x ≠ a y ∧ a x ≠ b y ∧
      quart (a x) (b x) (a y) (b y) ≠ quart (a z) (b z) (a w) (b w) := by
  let E := (S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ a p.1 ≠ b p.2
  let label := fun p : Point × Point => d p.1 p.2
  have maps : Set.MapsTo label E (Shapes.distances S) := by
    intro p hp
    obtain ⟨h,n,_⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨Core.d_ne n,mem_image.mpr ⟨p,h,rfl⟩⟩
  obtain ⟨r,_,hr⟩ : ∃ r ∈ Shapes.distances S, 32 < (E.filter fun p => label p = r).card := by
    by_contra! bad
    have cap : E.card ≤ (C*S.card)*32 := by
      rw [card_eq_sum_card_fiberwise maps]
      exact (sum_le_sum bad).trans (by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right 32 hd)
    have big := Nat.mul_lt_mul_of_pos_right hn (by omega : 0 < S.card)
    have g := good_card S a b ib
    change S.card*S.card ≤ E.card + 2*S.card at g
    rw [show (32*C+2)*S.card = (C*S.card)*32 + 2*S.card by ring] at big
    omega
  let T := E.filter fun p => label p = r
  have edges (p) (h : p ∈ T) : p.1 ∈ S ∧ p.2 ∈ S :=
    mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1
  have inj : Set.InjOn (fun p : Point × Point => a p.1) T := by
    intro p hp' q hq eq
    obtain ⟨h₁,h₂⟩ := edges _ hp'
    obtain ⟨h₃,h₄⟩ := edges _ hq
    have u := ia h₁ h₃ eq
    have l : d p.1 p.2 = d q.1 q.2 := (mem_filter.mp hp').2.trans (mem_filter.mp hq).2.symm
    rw [← u] at l
    exact Prod.ext u (pin_inj hp h₁ h₂ h₄ l)
  obtain ⟨p,hp',q,hq,diff⟩ := different_quartic T (fun p => a p.1) (fun p => b p.1)
    (fun p => a p.2) (fun p => b p.2) (fun i hi => ha _ (edges _ hi).1)
    (fun i hi => hb _ (edges _ hi).1) inj hr
  obtain ⟨h₁,h₂⟩ := edges _ hp'
  obtain ⟨h₃,h₄⟩ := edges _ hq
  obtain ⟨_,ne,ab⟩ := mem_filter.mp (mem_filter.mp hp').1
  exact ⟨_,h₁,_,h₂,_,h₃,_,h₄,(mem_filter.mp hp').2.trans (mem_filter.mp hq).2.symm,
    fun e => ne (ia h₁ h₂ e),ab,diff⟩

#print axioms repeated_quartics
end Erdos657.Velocity.Flux
