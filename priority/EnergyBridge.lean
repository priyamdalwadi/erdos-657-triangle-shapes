import Erdos657.Frontier
import Progression

/-!
The only external input here is a finite additive-combinatorics estimate.
The call to difference_growth does not use a planar distance result.
-/

namespace Erdos657.Finite
open Finset Lower
open scoped Pointwise

theorem differences : DifferenceGrowth := by
  intro r hr K V hn hp
  have h : ThreeAPFree (V : Set (Plane K)) := by
    intro x hx y hy z hz he
    have hxz := hp x hx y hy z hz he
    subst z
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    simp only [Prod.fst_add, Prod.snd_add] at h₁ h₂
    apply Prod.ext <;> linarith
  exact (Progression.difference_growth V h hr hn).trans
    (Nat.mul_le_mul_right _ (by decide : 11 ≤ 2^40))

theorem progression_energy : ProgressionEnergy := progression_of_growth differences

theorem many_of_mixed_records (mixed : MixedInput) (observations : RecordInput) :
    Reduction.ManyShapes := Frontier.shapes mixed differences observations

#print axioms differences
#print axioms progression_energy
#print axioms many_of_mixed_records

end Erdos657.Finite
