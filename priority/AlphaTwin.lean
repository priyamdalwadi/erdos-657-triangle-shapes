import AlphaTypes
import RevSpin

/-!
# Two large parallel fibers
-/

noncomputable section
namespace Erdos657.Geometry.Residues
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate WithZero

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {F : Type} [Field F]
  {X Y : Plane K → F} {C M D : ℕ}

def Twin : Prop :=
  ∀ C M : ℕ, ∃ D n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    ∀ (F : Type) [Field F] (X Y : Plane K → F), Rules P X Y →
    ∀ U ⊆ P, ∀ V ⊆ P, P.card ≤ M * U.card → P.card ≤ M * V.card →
    ∀ a b : F, a ≠ b → (∀ x ∈ U, X x = a) → (∀ x ∈ V, X x = b) →
    Heavy P X Y D

end Erdos657.Geometry.Residues
