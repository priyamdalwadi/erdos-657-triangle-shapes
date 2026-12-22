import AtomMarginal
import CodeRules
import FirstPin
import Pinning
import HyperCount
import Twin
import AlphaFew

/-!
# Bounding all joint values at one prime
-/

noncomputable section
namespace Erdos657.Geometry.Residues
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate WithZero

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {F : Type} [Field F]
  {X Y : Plane K → F} {C M D : ℕ}

variable {f g : Plane K → ℤᵐ⁰} {r s : ℤᵐ⁰} {J H : ℕ}

theorem spread_values (h : SpreadAt P f r M)
    (eq : ∀ x ∈ P, ∀ y ∈ P, X x = X y ↔ f (x-y) < r) : Spread P X M := by
  intro x hx
  refine (h.2.2 _ hx).trans (Nat.mul_le_mul_right _ (card_le_card ?_))
  intro y hy
  obtain ⟨hy,e⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,fun he => (not_lt.mpr e.ge) ((eq y hy x hx).mp he)⟩

theorem large_value (h : LargeAt P f r D)
    (eq : ∀ x ∈ P, ∀ y ∈ P, X x = X y ↔ f (x-y) < r) :
    ∃ a : F, P.card ≤ D * (P.filter fun y => X y = a).card := by
  obtain ⟨x,hx,h⟩ := h
  refine ⟨X x,h.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro y hy
  obtain ⟨hy,e⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,(eq y hy x hx).mpr e⟩

variable [NumberField (complexField K)] {p : Prime K}

theorem local_models (P : Finset (Plane K)) (p : Prime K) :
    Models P (radius p) (radius p ∘ mirror) := by
  intro U _ hu r s hr hs
  exact residue_rules hu hr hs

theorem digit_size {B : ℕ}
    (eq : ∀ x ∈ P, ∀ y ∈ P, (X x = X y ↔ radius p (x-y) < r) ∧
      (Y x = Y y ↔ (radius p ∘ mirror) (x-y) < s))
    (size : (P.image fun x => (X x,Y x)).card ≤ B) :
    (digits P p r s).card ≤ B := by
  let A := fun z : F × F => P.filter fun y => X y = z.1 ∧ Y y = z.2
  refine le_trans (card_le_card ?_) (card_image_le.trans size :
    ((P.image fun x => (X x,Y x)).image A).card ≤ B)
  intro T ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  refine mem_image.mpr ⟨_,mem_image_of_mem (fun x => (X x,Y x)) hx,?_⟩
  ext y
  simp only [digitClass,A,mem_filter]
  exact and_congr_right fun hy => and_congr (eq y hy x hx).1 (eq y hy x hx).2

theorem axes : Axes := axes_of_few few_direct
theorem hyperbola : Hyperbola := hyperbola_of_few few_direct
theorem twin : Twin := twin_of_few few_reverse

#print axioms axes
#print axioms hyperbola
#print axioms twin

end Erdos657.Geometry.Residues
