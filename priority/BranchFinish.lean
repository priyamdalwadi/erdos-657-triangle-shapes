import BranchLimit
import BranchBudget
import BranchTree

/-!
# One simultaneous refinement at a time suffices for all the local records
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} {P T : Finset (Plane K)} {C J L : ℕ}

theorem regions_of_step (h : StepInput) : RegionInput := by
  intro C b
  obtain ⟨H,B,d,h₀,bud,ready⟩ := step_budget h C b
  obtain ⟨L,m,stop⟩ := branch_limit C b d
  obtain ⟨r,n,steps⟩ := ready L
  obtain ⟨M,tree⟩ := tree_bound H B L 0 (Nat.zero_le _) bud
  refine ⟨M,r,max m n,?_⟩
  intro K hK P hn hp hd
  let _ : NumberField (complexField K) := complexField_numberField hK
  intro _
  obtain ⟨hm,hn⟩ := max_le_iff.mp hn
  obtain ⟨E,sub,small,I,hi,reg⟩ := tree K P C r d (steps K hK P hn hp hd)
    (stop K hK P hm hp hd) P Subset.rfl
  rw [h₀] at small
  refine ⟨E,sub,small,I,hi,?_⟩
  intro x hx he p hchar
  have tr : Trace P P p d 0 := ⟨fun _ => 0,fun _ i => False.elim (by omega),
    fun _ _ _ j => False.elim (by omega)⟩
  exact (reg p hchar tr).regional hx he

#print axioms regions_of_step

end Erdos657.Lower.LocalSites
