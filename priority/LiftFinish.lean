import LiftBuild
import LiftTable

/-!
# The local argument from a cardinality bound on the digit partition
-/


noncomputable section
namespace Erdos657.Geometry.Arrays
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate WithZero

variable {K : Subfield ℝ} {U : Finset (Plane K)} {I : Finset (Plane K → Vec)}
  {E : Finset (PairSite K)} {C N : ℕ} {R ε ρ : ℝ}


theorem lift_of_alphabet (h : AlphabetInput) : LiftInput := by
  intro C b M
  obtain ⟨B,r,n,count⟩ := h C b M
  obtain ⟨q,μ,hμ,table⟩ := lift_table (2*B)
  have ht : TableAt (2*B) q μ := table
  obtain ⟨R,δ,hδ,realize⟩ := realize_digits (B:=B) M hμ ht
  refine ⟨R,δ,hδ,max r q,n+1,?_⟩
  intro K hK P hn hp hd
  let _ : NumberField (complexField K) := complexField_numberField hK
  intro _ S sub size p hc u v a
  obtain ⟨hr,hq⟩ := max_le_iff.mp hc
  exact realize K S (card_pos.mp (by omega)) p hq C u v a
    (count K hK P (by omega) hp hd S sub size p hr u v a)

theorem regions_of_alphabet (h : AlphabetInput) : RegionInput := regions_of_lift (lift_of_alphabet h)

#print axioms lift_of_alphabet
#print axioms regions_of_alphabet

end Erdos657.Geometry.Arrays
