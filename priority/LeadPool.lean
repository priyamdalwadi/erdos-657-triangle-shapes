import BranchLimit

/-!
# Large populations with two nonconstant leading digits
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} {P T : Finset (Plane K)} {C J L : ℕ}

variable [NumberField (complexField K)]

def SpreadAt (U : Finset (Plane K)) (f : Plane K → ℤᵐ⁰) (r : ℤᵐ⁰) (M : ℕ) : Prop :=
  0 < r ∧ (∀ x ∈ U, ∀ y ∈ U, f (y-x) ≤ r) ∧
    (∀ x ∈ U, U.card ≤ (U.filter fun y => f (y-x) = r).card * M)

def Balanced (U : Finset (Plane K)) (p : Prime K) (M : ℕ) : Prop :=
  (∃ r, SpreadAt U (radius p) r M) ∧ (∃ s, SpreadAt U (radius p ∘ mirror) s M)

def paired (P : Finset (Plane K)) (p : Prime K) (a b : Plane K) (r s : ℤᵐ⁰) :=
  ball P (radius p) a r ∩ ball P (radius p ∘ mirror) b s

def Fit (P : Finset (Plane K)) (p : Prime K) (m k : ℕ) : Prop :=
  ∃ (a b : Plane K) (r s : ℤᵐ⁰), 0 < r ∧ 0 < s ∧
  (P.card - (paired P p a b r s).card) * k ≤ P.card ∧
  (∀ x ∈ P, P.card < (P.card - (P.filter fun y => radius p (y-x) < r).card) * m) ∧
  (∀ x ∈ P, P.card < (P.card - (P.filter fun y =>
    (radius p ∘ mirror) (y-x) < s).card) * m)

end Erdos657.Lower.LocalSites
