import LeadFinish

/-!
# Common families of large joint leading-digit classes
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} {P T : Finset (Plane K)} {C J L : ℕ}

variable [NumberField (complexField K)]

def digitClass (S : Finset (Plane K)) (p : Prime K) (r s : ℤᵐ⁰) (x : Plane K) :=
  S.filter fun y => radius p (y-x) < r ∧ (radius p ∘ mirror) (y-x) < s

def digits (S : Finset (Plane K)) (p : Prime K) (r s : ℤᵐ⁰) :=
  S.image (digitClass S p r s)

def Active (S : Finset (Plane K)) (p : Prime K) (r s : ℤᵐ⁰) (C M : ℕ) :=
  SpreadAt S (radius p) r M ∧ SpreadAt S (radius p ∘ mirror) s M ∧ ¬ Terminal S p C 20000

def ClassInput : Prop :=
  ∀ C b M : ℕ, ∃ B : ℕ, ∀ H : ℕ, 0 < H → ∃ N r n₀ : ℕ,
    ∀ K : Subfield ℝ, ∀ hK : DegreeAtMost K b, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    let _ : NumberField (complexField K) := complexField_numberField hK
    ∀ S ⊆ P, P.card ≤ 40000*S.card →
    ∃ I : Finset (Finset (Plane K)), I.card ≤ N ∧
      ∀ p : Prime K, r ≤ characteristic (complexField K) p →
      ∀ u v : ℤᵐ⁰, Active S p u v C M →
      (digits S p u v).card ≤ B ∧
      ∀ A ∈ digits S p u v, S.card ≤ A.card*H → A ∈ I

end Erdos657.Lower.LocalSites
