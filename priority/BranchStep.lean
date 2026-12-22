import RichJoined

/-!
# A simultaneous single refinement on a large population
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} {P T : Finset (Plane K)} {C J L : ℕ}

variable [NumberField (complexField K)]

def Layer (P T : Finset (Plane K)) (p : Prime K) (D : ℕ) (r : ℤᵐ⁰) : Prop :=
  0 < r ∧ (∀ x ∈ T, ∀ y ∈ T, radius p (x-y) < r) ∧
  P.card ≤ (P.filter fun x => ∀ y ∈ T, radius p (x-y) = r).card * D

def Trace (P T : Finset (Plane K)) (p : Prime K) (d : ℕ → ℕ) (k : ℕ) : Prop :=
  ∃ r : ℕ → ℤᵐ⁰, (∀ i < k, Layer P T p (d i) (r i)) ∧
    ∀ i j, i < j → j < k → r j < r i

def Child (P S T : Finset (Plane K)) (p : Prime K) (D : ℕ) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, Layer P T p D (radius p (x-y))

def Cut (I : Finset (Finset (Plane K))) (p : Prime K) (x z : Plane K) : Prop :=
  distinctRegions I (radius p) x z ∨ distinctRegions I (radius p ∘ mirror) x z

def Step (P S E : Finset (Plane K)) (I : Finset (Finset (Plane K)))
    (p : Prime K) (C D : ℕ) : Prop :=
  ∀ x ∈ S, x ∉ E → ∃ T ∈ I, T ⊆ S ∧ x ∈ T ∧
    (20000*T.card ≤ P.card ∨ Terminal T p C 20000 ∨ Child P S T p D) ∧
    ∀ z ∈ S, z ∉ E → z ∉ T → Cut I p x z

def StepInput : Prop :=
  ∀ C b H : ℕ, 0 < H → ∃ B D r n₀ : ℕ,
    ∀ K : Subfield ℝ, ∀ hK : DegreeAtMost K b, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    let _ : NumberField (complexField K) := complexField_numberField hK
    ∀ S ⊆ P, P.card ≤ 20000*S.card →
    ∃ E ⊆ P, E.card * H ≤ P.card ∧ ∃ I : Finset (Finset (Plane K)), I.card ≤ B ∧
      ∀ p : Prime K, r ≤ characteristic (complexField K) p → Step P S E I p C D

end Erdos657.Lower.LocalSites
