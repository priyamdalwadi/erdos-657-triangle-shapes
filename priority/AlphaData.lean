import LiftBuild

/-!
# The incidence problem for a pair of residue coordinates

The parallelism laws are homogeneous. They make sense even when an
entire coordinate difference vanishes after reduction.
-/

noncomputable section
namespace Erdos657.Geometry.Residues
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate WithZero

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {F : Type} [Field F]
  {X Y : Plane K → F} {C M D : ℕ}

def Parallel (P : Finset (Plane K)) (f : Plane K → Plane K) (X Y : Plane K → F) : Prop :=
  ∀ g : Turn K, ∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧
    ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, ∀ w ∈ P,
    Hit g (f x) z → Hit g (f y) w → b * (Y z - Y w) = a * (X x - X y)

structure Rules (P : Finset (Plane K)) (X Y : Plane K → F) : Prop where
  prod : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, ∀ w ∈ P,
    len (x,y) = len (z,w) → (X x-X y)*(Y x-Y y) = (X z-X w)*(Y z-Y w)
  directX : Parallel P id X X
  directY : Parallel P id Y Y
  reverseX : Parallel P mirror Y X
  reverseY : Parallel P mirror X Y

def Heavy (P : Finset (Plane K)) (X Y : Plane K → F) (D : ℕ) : Prop :=
  ∃ x ∈ P, P.card ≤ D * (P.filter fun y => X y = X x ∧ Y y = Y x).card

def Spread (P : Finset (Plane K)) (X : Plane K → F) (M : ℕ) : Prop :=
  ∀ x ∈ P, P.card ≤ (P.filter fun y => X y ≠ X x).card * M

def Hyperbola : Prop :=
  ∀ C : ℕ, ∃ D n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    ∀ (F : Type) [Field F] (X Y : Plane K → F), Rules P X Y →
    ∀ c : F, c ≠ 0 → (∀ x ∈ P, X x * Y x = c) → Heavy P X Y D

def Axes : Prop :=
  ∀ C M : ℕ, ∃ D n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    ∀ (F : Type) [Field F] (X Y : Plane K → F), Rules P X Y →
    ∀ U ⊆ P, ∀ V ⊆ P, P.card ≤ M * U.card → P.card ≤ M * V.card →
    (∀ x ∈ U, X x = 0 ∧ Y x ≠ 0) → (∀ x ∈ V, X x ≠ 0 ∧ Y x = 0) →
    Heavy (U ∪ V) X Y D

def Pinning : Prop :=
  ∀ C M D : ℕ, ∃ B n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    ∀ (F : Type) [Field F] (X Y : Plane K → F), Rules P X Y →
    Spread P X M → Spread P Y M → Heavy P X Y D →
    (P.image fun x => (X x,Y x)).card ≤ B

end Erdos657.Geometry.Residues
