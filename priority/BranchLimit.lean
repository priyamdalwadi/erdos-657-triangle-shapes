import BranchPath
import BranchAnchor

/-!
# A uniform depth bound for all primes at once
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} {P T : Finset (Plane K)} {C J L : ℕ}

theorem branch_limit (C b : ℕ) (d : ℕ → ℕ) :
    ∃ L n₀ : ℕ, ∀ K : Subfield ℝ, ∀ hK : DegreeAtMost K b,
    ∀ P : Finset (Plane K), n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    let _ : NumberField (complexField K) := complexField_numberField hK
    ∀ p : Prime K, ∀ T ⊆ P, P.card ≤ 20000*T.card → ¬ Trace P T p d L := by
  obtain ⟨J,n,_,anchor⟩ := branch_anchor C b
  obtain ⟨L,hL⟩ := branch_depth C J d
  refine ⟨L,n+1,?_⟩
  intro K hK P hn hp hd
  let _ : NumberField (complexField K) := complexField_numberField hK
  intro _ p T sub hT
  obtain ⟨o,ho,r,hr,h⟩ := anchor K hK P (by omega) hp hd p T sub hT
  exact hL K P (by omega) hp hd p T sub o ho r hr h

#print axioms branch_limit

end Erdos657.Lower.LocalSites
