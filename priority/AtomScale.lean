import AlphaTwin
import PinRules

/-!
# The two residue values determined by separated closed balls
-/

noncomputable section
namespace Erdos657.Geometry.Residues
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate WithZero

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {F : Type} [Field F]
  {X Y : Plane K → F} {C M D : ℕ}

variable {f g : Plane K → ℤᵐ⁰} {r s : ℤᵐ⁰} {J H : ℕ}

def Models (P : Finset (Plane K)) (f g : Plane K → ℤᵐ⁰) :=
  ∀ U ⊆ P, U.Nonempty → ∀ r s : ℤᵐ⁰,
    SpreadAt U f r U.card → SpreadAt U g s U.card →
    ∃ (F : Type) (_ : Field F) (X Y : Plane K → F), Rules U X Y ∧
      ∀ x ∈ U, ∀ y ∈ U, (X x = X y ↔ f (x-y) < r) ∧ (Y x = Y y ↔ g (x-y) < s)

theorem Models.swap (h : Models P f g) : Models P g f := by
  intro U sub hu s r hs hr
  obtain ⟨F,i,X,Y,rules,eq⟩ := h U sub hu r s hr hs
  exact ⟨F,i,Y,X,rules.swap,fun x hx y hy => (eq x hx y hy).symm⟩

theorem attained (h : 0 < r) (top : ∀ x ∈ P, ∀ y ∈ P, f (y-x) ≤ r)
    (far : ∀ x ∈ P, ∃ y ∈ P, ¬ f (y-x) < r) : SpreadAt P f r P.card := by
  refine ⟨h,top,fun x hx => ?_⟩
  obtain ⟨y,hy,ne⟩ := far _ hx
  have pos : 0 < (P.filter fun y => f (y-x) = r).card :=
    card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,le_antisymm (top x hx y hy) (le_of_not_gt ne)⟩⟩
  exact Nat.le_mul_of_pos_left _ pos

theorem closed_center (hg : Ultra g) {x : Plane K} (hx : x ∈ P) (s : ℤᵐ⁰) :
    x ∈ ball P g x s := by
  refine mem_filter.mpr ⟨hx,?_⟩
  rw [sub_self,hg.zero]
  exact zero_le

theorem gap_scale (hg : Ultra g) {x y : Plane K} (hx : x ∈ P) (hy : y ∈ P)
    (far : y ∉ ball P g x s) :
    let T := ball P g x s ∪ ball P g y s
    s < g (y-x) ∧ SpreadAt T g (g (y-x)) T.card := by
  have hs : s < g (y-x) := lt_of_not_ge (fun e => far (mem_filter.mpr ⟨hy,e⟩))
  let T := ball P g x s ∪ ball P g y s
  have top (z) (hz : z ∈ T) : g (z-x) ≤ g (y-x) := by
    rcases mem_union.mp hz with h|h
    · exact (mem_filter.mp h).2.trans hs.le
    have inv : g (y-z) ≤ s := hg.diameter (closed_center hg hy s) h
    simpa only [sub_sub_sub_cancel_left] using hg.sub (y-x) (y-z) _ le_rfl (inv.trans hs.le)
  refine ⟨hs,attained (zero_le.trans_lt hs) ?_ ?_⟩
  · intro u hu v hv
    simpa only [sub_sub_sub_cancel_right] using hg.sub (v-x) (u-x) _ (top v hv) (top u hu)
  intro z hz
  by_contra! bad
  have u := bad x (mem_union_left _ (closed_center hg hx s))
  have v := bad y (mem_union_right _ (closed_center hg hy s))
  have e := hg.sub (y-z) (x-z) (max (g (y-z)) (g (x-z))) (le_max_left _ _) (le_max_right _ _)
  rw [sub_sub_sub_cancel_right] at e
  exact (max_lt v u).not_ge e

theorem sub_proper (hp : Proper P) (sub : U ⊆ P) : Proper U :=
  fun x hx y hy z hz => hp x (sub hx) y (sub hy) z (sub hz)

theorem sub_distances (hd : (distances P).card ≤ C * P.card)
    (sub : U ⊆ P) (size : P.card ≤ M * U.card) :
    (distances U).card ≤ C*M*U.card := by
  have d : distances U ⊆ distances P := by
    intro v hv
    obtain ⟨ne,h⟩ := mem_erase.mp hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact mem_erase.mpr ⟨ne,mem_image.mpr ⟨e,product_subset_product sub sub he,rfl⟩⟩
  rw [mul_assoc]
  exact (card_le_card d).trans (hd.trans (Nat.mul_le_mul_left _ size))


#print axioms gap_scale
end Erdos657.Geometry.Residues
