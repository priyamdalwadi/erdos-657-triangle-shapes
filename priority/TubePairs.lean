import TubeMark

/-!
# One of the two target orders carries an approximate shift
-/

noncomputable section
namespace Erdos657.Geometry.Tube
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {C N J W : ℕ}
  {S : Finset (Quad K)} {X : Plane K → ℂ} {r : ℝ}

def aligned (P : Finset (Plane K)) (X : Plane K → ℂ) (r : ℝ) :=
  (couples P.offDiag).filter (Close X r)

def ApproxSquare (P : Finset (Plane K)) (X : Plane K → ℂ) (r : ℝ) :=
  ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, ∀ w ∈ P, len (x,y) = len (z,w) →
    ‖(X x-X y)^2 - (X z-X w)^2‖ ≤ r^2

theorem choose_order (h : ApproxSquare P X r) (hr : 0 < r) {p : Quad K}
    (hp : p ∈ couples P.offDiag) : Close X r p ∨ Close X r (rev p) := by
  obtain ⟨hp,e⟩ := mem_filter.mp hp
  obtain ⟨a,b⟩ := mem_product.mp hp
  obtain ⟨hx,hy,_⟩ := mem_offDiag.mp a
  obtain ⟨hz,hw,_⟩ := mem_offDiag.mp b
  have u := h _ hx _ hy _ hz _ hw e
  have fact : (X p.1.1-X p.1.2)^2 - (X p.2.1-X p.2.2)^2 =
      ((X p.2.2-X p.1.1)-(X p.2.1-X p.1.2)) *
        ((X p.2.1-X p.1.1)-(X p.2.2-X p.1.2)) := by ring
  rw [fact,norm_mul,sq] at u
  unfold Close
  by_contra! bad
  exact u.not_gt (mul_lt_mul bad.1 bad.2.le hr (hr.trans bad.1).le)

theorem aligned_size (h : ApproxSquare P X r) (hr : 0 < r) :
    (couples P.offDiag).card ≤ 2 * (aligned P X r).card := by
  have symm : ∀ e ∈ P.offDiag, e.swap ∈ P.offDiag := by
    intro e he
    obtain ⟨a,b,n⟩ := mem_offDiag.mp he
    exact mem_offDiag.mpr ⟨b,a,n.symm⟩
  have sub : couples P.offDiag ⊆ aligned P X r ∪ (aligned P X r).image rev := by
    intro p hp
    rcases choose_order h hr hp with a|a
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,a⟩)
    exact mem_union_right _ (mem_image.mpr ⟨rev p,mem_filter.mpr ⟨couples_rev symm hp,a⟩,rfl⟩)
  rw [two_mul]
  exact ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add le_rfl card_image_le)

theorem aligned_lower (hn : 2 ≤ P.card) (hd : (distances P).card ≤ C*P.card)
    (h : ApproxSquare P X r) (hr : 0 < r) :
    P.card^3 ≤ 8*C*(aligned P X r).card := by
  have off : P.offDiag ⊆ P ×ˢ P := by
    intro e he
    obtain ⟨a,b,_⟩ := mem_offDiag.mp he
    exact mem_product.mpr ⟨a,b⟩
  have e : P.card^2 ≤ 2*P.offDiag.card := by
    rw [sq,offDiag_card]
    have u := Nat.mul_le_mul_right P.card hn
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < P.card by omega)
  calc
    _ = (P.card^2)^2 := by ring
    _ ≤ (2*P.offDiag.card)^2 := Nat.pow_le_pow_left e 2
    _ = 4*P.offDiag.card^2 := by ring
    _ ≤ 4*((C*P.card)*(2*(aligned P X r).card)) :=
      Nat.mul_le_mul_left _ ((couples_lower off (fun _ he => (mem_offDiag.mp he).2.2)).trans
        (Nat.mul_le_mul hd (aligned_size h hr)))
    _ = _ := by ring

#print axioms aligned_lower

end Erdos657.Geometry.Tube
