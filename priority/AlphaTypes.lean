import AlphaData

/-!
# Marked comparisons with two possible values per motion
-/

noncomputable section
namespace Erdos657.Geometry.Residues
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate WithZero

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {F : Type} [Field F]
  {X Y : Plane K → F} {C M D : ℕ}

def Few (op : ∀ {K : Subfield ℝ}, Quad K → Turn K) : Prop :=
  ∀ C W : ℕ, ∃ J n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    ∀ (F : Type) [Field F] (X Y : Plane K → F), ¬ Heavy P X Y J →
    ∀ L ⊆ P ×ˢ P, ∀ (c : Plane K × Plane K → F),
      (∀ x ∈ P, ∀ z ∈ P, ∀ w ∈ P, (x,z) ∈ L → (x,w) ∈ L →
        c (x,z) = c (x,w) → X z = X w ∧ Y z = Y w) →
    ∀ S ⊆ cycles P P, Matches S L →
      (∀ p ∈ S, c (p.1.1,p.2.2) = c (p.1.2,p.2.1)) →
      (∀ g : Turn K, ∃ a b : F × F, ∀ p ∈ S, op p = g →
        ((X p.1.1,Y p.1.1) = a ∨ (X p.1.1,Y p.1.1) = b) ∧
        ((X p.1.2,Y p.1.2) = a ∨ (X p.1.2,Y p.1.2) = b)) →
    W * S.card ≤ P.card^3

#check Few (@spin)
end Erdos657.Geometry.Residues
