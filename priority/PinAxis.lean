import PinCount

/-!
# A second pin on the opposite axis

Given a large value off the origin of one axis, the pinned product
distinguishes all values on the other axis. We only need one large
product fiber on that opposite axis.
-/

noncomputable section
namespace Erdos657.Geometry.Residues
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {F : Type} [Field F]
  {X Y : Plane K → F} {C M D : ℕ}

theorem opposite_atom {x : Plane K} (hp : Proper P) (hd : (distances P).card ≤ C*P.card)
    (h : Rules P X Y) (a : Atom P X Y x D) (sub : V ⊆ P) (size : P.card ≤ M*V.card)
    (diff : ∀ y ∈ V, X y ≠ X x ∧ Y y ≠ Y x)
    (line : ∀ z ∈ V, ∀ y ∈ V, X z = X y ∨ Y z = Y y) :
    ∃ y ∈ V, Atom P X Y y (M * pinBound C D) := by
  obtain ⟨y,hy,level⟩ := pin_level hp hd h a sub size
  refine ⟨y,hy,sub hy,level.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro z hz
  obtain ⟨hz,e⟩ := mem_filter.mp hz
  obtain ⟨hx,hy'⟩ := diff y hy
  refine mem_filter.mpr ⟨sub hz,?_⟩
  rcases line z hz y hy with u | v
  · rw [u] at e
    exact ⟨u,sub_left_inj.mp (mul_left_cancel₀ (sub_ne_zero.mpr hx) e)⟩
  rw [v] at e
  exact ⟨sub_left_inj.mp (mul_right_cancel₀ (sub_ne_zero.mpr hy') e),v⟩

theorem axis_pins {o : Plane K} (hp : Proper P) (hd : (distances P).card ≤ C*P.card)
    (h : Rules P X Y) (u : U ⊆ P) (v : V ⊆ P)
    (su : P.card ≤ M*U.card) (sv : P.card ≤ M*V.card)
    (left : ∀ x ∈ U, X x = X o ∧ Y x ≠ Y o)
    (right : ∀ x ∈ V, X x ≠ X o ∧ Y x = Y o)
    (heavy : Heavy (U ∪ V) X Y D) :
    (P.image fun x => (X x,Y x)).card ≤
      pinBound C (M*D) * pinBound C (M * pinBound C (M*D)) * 2 := by
  obtain ⟨x,hx,hx'⟩ := heavy
  have hu : P.card ≤ M*(U ∪ V).card :=
    su.trans (Nat.mul_le_mul_left _ (card_le_card subset_union_left))
  have a := atom_of_subset (D := D) (x := x) (X := X) (Y := Y)
    (union_subset u v) hu ⟨hx,hx'⟩
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨xe,yn⟩ := left x hx
    have diff (y) (hy : y ∈ V) : X y ≠ X x ∧ Y y ≠ Y x := by
      rw [xe,(right y hy).2]
      exact ⟨(right y hy).1,yn.symm⟩
    obtain ⟨y,hy,b⟩ := opposite_atom hp hd h a v sv diff (fun z hz y hy =>
      Or.inr ((right z hz).2.trans (right y hy).2.symm))
    exact pin_result hp hd h a b (diff y hy).1 (diff y hy).2
  obtain ⟨xn,ye⟩ := right x hx
  have diff (y) (hy : y ∈ U) : X y ≠ X x ∧ Y y ≠ Y x := by
    rw [ye,(left y hy).1]
    exact ⟨xn.symm,(left y hy).2⟩
  obtain ⟨y,hy,b⟩ := opposite_atom hp hd h a u su diff (fun z hz y hy =>
    Or.inl ((left z hz).1.trans (left y hy).1.symm))
  exact pin_result hp hd h a b (diff y hy).1 (diff y hy).2

#print axioms axis_pins

end Erdos657.Geometry.Residues
