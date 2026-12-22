import LeadAssembly
import LeadBalance
import LeadFit
import LeadWindows
import BranchFinish

/-!
# Common large populations supporting the two leading digits
The error allowances may decrease at any rate before the window
theorem chooses its finite index bound.
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} {P T : Finset (Plane K)} {C J L : ℕ}

private theorem charge {α : Type} [DecidableEq α] (A : ℕ → Finset α) (L N H : ℕ)
    (h : ∀ i, (A i).card*(H*2^(i+1)) ≤ N) :
    ((range L).biUnion A).card * H ≤ N := by
  have aux (k : ℕ) : ((∑ i ∈ range k, (A i).card)*H)*2^k + N ≤ N*2^k := by
    induction k with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ,pow_succ]
      have h' := h i
      rw [pow_succ] at h'
      linarith only [ih,h']
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^L)
  exact (Nat.le_add_right _ N).trans (aux L)

def reserve (C H i a : ℕ) :=
  2*a + 4*(C+1)*(2*a)^2 + 2*(C+1)*(2*a)*(H*2^(i+1))

theorem pools : PoolInput := by
  intro C b H hH
  let m : ℕ → ℕ := Nat.rec 3 (fun i a => 2 * reserve C H i a)
  let k (i : ℕ) := reserve C H i (m i)
  have next (i) : m (i+1) = 2*k i := rfl
  have grow (i) : 2*m i ≤ m (i+1) := by
    rw [next i]
    unfold k reserve
    omega
  have hm : Growth m := by
    refine ⟨?_,grow⟩
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact ih.trans ((by omega : m i ≤ 2*m i).trans (grow i))
  obtain ⟨L,n,found⟩ := window_pair C b m hm
  refine ⟨L,2*m L,n+3,?_⟩
  intro K hK P hn hp hd
  let _ : NumberField (complexField K) := complexField_numberField hK
  intro _
  let A (i : ℕ) := outliers P (m i) (k i)
  let U (i : ℕ) := P \ A i
  have pos (i) : 0 < m i := lt_of_lt_of_le (by decide) (hm.1 i)
  have h₁ (i) : 2*m i ≤ k i := by unfold k reserve; omega
  have h₂ (i) : 4*(C+1)*(2*m i)^2 ≤ k i := by unfold k reserve; omega
  have low (i) : (A i).card * (2*m i) ≤ P.card := by
    apply outlier_bound (by omega) hp hd (pos i) (h₁ i) (h₂ i)
    exact le_trans (by nlinarith only [Nat.zero_le ((C+1)*(2*m i)^2)] :
      2*(C+1)*(2*m i)*(2*m i) ≤ 4*(C+1)*(2*m i)^2) (h₂ i)
  have chargeA (i) : (A i).card*(H*2^(i+1)) ≤ P.card := by
    apply outlier_bound (by omega) hp hd (pos i) (h₁ i) (h₂ i)
    exact Nat.le_add_left _ _
  refine ⟨U,?_,?_,?_⟩
  · intro i _
    refine ⟨sdiff_subset,?_⟩
    have h := (Nat.mul_le_mul_left (A i).card
      (by have := pos i; omega : 2 ≤ 2*m i)).trans (low i)
    have e := card_sdiff_add_card_eq_card (show A i ⊆ P from filter_subset _ _)
    unfold U
    omega
  · refine (Nat.mul_le_mul_right _ (card_le_card ?_)).trans (charge A L P.card H chargeA)
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    refine mem_biUnion.mpr ⟨i,hi,?_⟩
    obtain ⟨hx,no⟩ := mem_sdiff.mp hx
    exact Classical.byContradiction fun ha => no (mem_sdiff.mpr ⟨hx,ha⟩)
  intro p
  obtain ⟨i,hi,r,s,a,a',b,b'⟩ := found K hK P (by omega) hp hd p
  have fit := window_fit p (by omega) (le_trans (by decide : 2 ≤ 3) (hm.1 i))
    (next i).ge a a' b b'
  exact ⟨i,hi,(fit.kept (low i)).mono (Nat.mul_le_mul_left _ (hm.mono hi.le))⟩

theorem regions_of_balanced (h : BalancedInput) : RegionInput :=
  regions_of_step (step_of_balanced pools h)

#print axioms pools
#print axioms regions_of_balanced

end Erdos657.Lower.LocalSites
