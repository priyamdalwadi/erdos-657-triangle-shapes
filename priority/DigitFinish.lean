import DigitDraw
import DigitChild
import DigitDiscard
import DigitInterval

/-!
# Finishing the local record from bounded families of large classes
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} {P T : Finset (Plane K)} {C J L : ℕ}

theorem balanced_of_classes (classes : ClassInput) : BalancedInput := by
  intro C b M H hH
  obtain ⟨B,m,N,r,n,inc,pos,budget,ready⟩ := class_schedule classes C b M H
  let R := range (B+1)
  refine ⟨(∑ i ∈ R, N i)+1,40000*M,r,n,?_⟩
  intro K hK P hn hp hd
  let _ : NumberField (complexField K) := complexField_numberField hK
  intro _ S sub size
  choose! I cap test using ready K hK P hn hp hd S sub size
  choose! E es el keep using fun i (hi : i < B+1) =>
    discard_subfamilies S (I i) (cap i hi) (budget i) (pos (i+1))
  let all := insert S (R.biUnion I)
  have del : R.biUnion E ⊆ P := by
    intro x hx
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hx
    exact sub (es i (mem_range.mp hi) h)
  refine ⟨R.biUnion E,del,?_,all,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos B)
    calc
      _ = (R.biUnion E).card*((B+1)*H) := Nat.mul_left_comm _ _ _
      _ ≤ (∑ i ∈ R, (E i).card)*((B+1)*H) := Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ ∑ _i ∈ R, S.card := by
        rw [sum_mul]
        exact sum_le_sum fun i hi => el i (mem_range.mp hi)
      _ = (B+1)*S.card := by rw [sum_const,smul_eq_mul,show R.card = B+1 from card_range _]
      _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card sub)
  · exact (card_insert_le _ _).trans (Nat.add_le_add
      (card_biUnion_le.trans (sum_le_sum fun i hi => cap i (mem_range.mp hi))) le_rfl)
  intro p hchar bal
  by_cases term : Terminal S p C 20000
  · intro x hx _
    exact ⟨S,mem_insert_self _ _,Subset.rfl,hx,Or.inr (Or.inl term),fun _ hz _ no =>
      (no hz).elim⟩
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := bal
  have act : Active S p u v C M := ⟨hu,hv,term⟩
  let F := digits S p u v
  have count : F.card ≤ B := (test 0 (Nat.succ_pos _) p hchar u v act).1
  obtain ⟨i,hi,e⟩ := gap_blocks S F count m inc
  have hi' : i < B+1 := Nat.lt_succ_of_le hi
  have hir : i ∈ R := mem_range.mpr hi'
  have big : largeBlocks S F (m i) ⊆ I i := by
    intro A ha
    obtain ⟨ha,hs⟩ := mem_filter.mp ha
    exact (test i hi' p hchar u v act).2 A ha hs
  have missing : (S \ (largeBlocks S F (m i)).biUnion id).card * m (i+1) ≤ B*S.card := by
    rw [e]
    exact uncovered_blocks S F count (digit_cover act)
  apply digit_step sub size act
  intro x hx he
  have h : x ∉ E i := fun hx => he (mem_biUnion.mpr ⟨i,hir,hx⟩)
  obtain ⟨A,ha,ax⟩ := keep i hi' _ big missing x hx h
  exact ⟨A,(mem_filter.mp ha).1,mem_insert_of_mem (mem_biUnion.mpr ⟨i,hir,big ha⟩),ax⟩

theorem regions_of_classes (classes : ClassInput) : RegionInput :=
  regions_of_balanced (balanced_of_classes classes)

#print axioms balanced_of_classes
#print axioms regions_of_classes

end Erdos657.Lower.LocalSites
