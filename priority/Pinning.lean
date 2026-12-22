import PinAxis

/-!
# From a heavy residue to a bounded joint alphabet

With a first pin chosen, either many sites are off both axes, or each
axis away from the origin contains many sites. A nonzero level in the
first case supplies a second pin by the hyperbola estimate. In the second
case the axes estimate supplies a pin on one axis and a product fiber
supplies a pin on the other. Both arguments count all joint values.
-/

noncomputable section
namespace Erdos657.Geometry.Residues
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {F : Type} [Field F]
  {X Y : Plane K → F} {C M D : ℕ}

private theorem restrict_proper (hp : Proper P) (sub : U ⊆ P) : Proper U :=
  fun x hx y hy z hz => hp x (sub hx) y (sub hy) z (sub hz)

private theorem restrict_distances (hd : (distances P).card ≤ C * P.card)
    (sub : U ⊆ P) (size : P.card ≤ M * U.card) :
    (distances U).card ≤ C*M*U.card := by
  have d : distances U ⊆ distances P := by
    intro v hv
    obtain ⟨ne,h⟩ := mem_erase.mp hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact mem_erase.mpr ⟨ne,mem_image.mpr ⟨e,product_subset_product sub sub he,rfl⟩⟩
  rw [mul_assoc]
  exact (card_le_card d).trans (hd.trans (Nat.mul_le_mul_left _ size))

private theorem half_axis {W : Finset (Plane K)} (small : ¬ P.card ≤ (2*M)*W.card)
    (mass : P.card ≤ U.card*M) (incl : U ⊆ V ∪ W) : P.card ≤ (2*M)*V.card := by
  have up := mass.trans (Nat.mul_le_mul_right M
    ((card_le_card incl).trans (card_union_le _ _)))
  linarith only [small,up]

theorem pinning (ha : Axes) (hh : Hyperbola) : Pinning := by
  intro C M D
  let m := 2*M
  let L := m * pinBound C D
  obtain ⟨A,nA,axes⟩ := ha C m
  obtain ⟨Q,nQ,hyper⟩ := hh (C*L)
  let B₁ := pinBound C D * pinBound C (L*Q) * 2
  let B₂ := pinBound C (m*A) * pinBound C (m * pinBound C (m*A)) * 2
  refine ⟨B₁+B₂,nA+L*nQ+1,?_⟩
  intro K P hn hp hd F inst X Y h hx hy first
  obtain ⟨o,ho,ho'⟩ := first
  have a : Atom P X Y o D := ⟨ho,ho'⟩
  let W := P.filter fun x => X x ≠ X o ∧ Y x ≠ Y o
  have ws : W ⊆ P := filter_subset _ _
  by_cases big : P.card ≤ m * W.card
  · obtain ⟨y,hy',count⟩ := pin_level hp hd h a ws big
    let c := (X y-X o)*(Y y-Y o)
    let T := W.filter fun x => (X x-X o)*(Y x-Y o) = c
    have ts : T ⊆ P := (filter_subset _ _).trans ws
    have size : P.card ≤ L * T.card := count
    have pos : 0 < L := Nat.pos_of_mul_pos_right ((card_pos.mpr
      (show P.Nonempty from ⟨o,ho⟩)).trans_le size)
    have enough : nQ ≤ T.card := Nat.le_of_mul_le_mul_left
      ((show L*nQ ≤ P.card by omega).trans size) pos
    obtain ⟨_,ex,ey⟩ := mem_filter.mp hy'
    have nz : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr ex) (sub_ne_zero.mpr ey)
    have ht := hyper K T enough (restrict_proper hp ts) (restrict_distances hd ts size)
      F _ _ ((h.shift (X o) (Y o)).mono ts) c nz (fun _ ht => (mem_filter.mp ht).2)
    obtain ⟨z,hz,mass⟩ := unshift_heavy ht
    have b := atom_of_subset ts size (show Atom T X Y z Q from ⟨hz,mass⟩)
    obtain ⟨_,ex',ey'⟩ := mem_filter.mp (mem_filter.mp hz).1
    exact (pin_result hp hd h a b ex' ey').trans (Nat.le_add_right B₁ B₂)
  let U := P.filter fun x => X x = X o ∧ Y x ≠ Y o
  let V := P.filter fun x => X x ≠ X o ∧ Y x = Y o
  have us : U ⊆ P := filter_subset _ _
  have vs : V ⊆ P := filter_subset _ _
  have mu : P.card ≤ m*U.card := by
    refine half_axis big (hy o ho) ?_
    intro z hz
    obtain ⟨hz,ne⟩ := mem_filter.mp hz
    by_cases e : X z = X o
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,e,ne⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hz,e,ne⟩)
  have mv : P.card ≤ m*V.card := by
    refine half_axis big (hx o ho) ?_
    intro z hz
    obtain ⟨hz,ne⟩ := mem_filter.mp hz
    by_cases e : Y z = Y o
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,ne,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hz,ne,e⟩)
  have axis := axes K P (by omega) hp hd F _ _ (h.shift (X o) (Y o)) U us V vs mu mv
    (fun _ ht => ⟨sub_eq_zero.mpr (mem_filter.mp ht).2.1,sub_ne_zero.mpr (mem_filter.mp ht).2.2⟩)
    (fun _ ht => ⟨sub_ne_zero.mpr (mem_filter.mp ht).2.1,sub_eq_zero.mpr (mem_filter.mp ht).2.2⟩)
  exact (axis_pins (o := o) hp hd h us vs mu mv (fun _ ht => (mem_filter.mp ht).2)
    (fun _ ht => (mem_filter.mp ht).2) (unshift_heavy axis)).trans (Nat.le_add_left B₂ B₁)

#print axioms pinning

end Erdos657.Geometry.Residues
