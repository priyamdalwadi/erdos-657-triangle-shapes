import LeadPool
import BranchTree

/-!
# Lifting refinements from simultaneous balanced populations
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} {P T : Finset (Plane K)} {C J L : ℕ}

def PoolInput : Prop :=
  ∀ C b H : ℕ, 0 < H → ∃ L M n₀ : ℕ, ∀ K : Subfield ℝ,
    ∀ hK : DegreeAtMost K b, ∀ P : Finset (Plane K), n₀ ≤ P.card → Proper P →
    (distances P).card ≤ C * P.card →
    let _ : NumberField (complexField K) := complexField_numberField hK
    ∃ U : ℕ → Finset (Plane K), (∀ i < L, U i ⊆ P ∧ P.card ≤ 2*(U i).card) ∧
      ((range L).biUnion fun i => P \ U i).card * H ≤ P.card ∧
      ∀ p : Prime K, ∃ i < L, Balanced (U i) p M

def BalancedInput : Prop :=
  ∀ C b M H : ℕ, 0 < H → ∃ B D r n₀ : ℕ,
    ∀ K : Subfield ℝ, ∀ hK : DegreeAtMost K b, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    let _ : NumberField (complexField K) := complexField_numberField hK
    ∀ S ⊆ P, P.card ≤ 40000*S.card →
    ∃ E ⊆ P, E.card * H ≤ P.card ∧ ∃ I : Finset (Finset (Plane K)), I.card ≤ B ∧
      ∀ p : Prime K, r ≤ characteristic (complexField K) p → Balanced S p M → Step P S E I p C D

private theorem sub_proper {S : Finset (Plane K)} (hp : Proper P) (sub : S ⊆ P) :
    Proper S := by
  intro x hx y hy z hz
  exact hp _ (sub hx) _ (sub hy) _ (sub hz)

private theorem sub_lengths {S : Finset (Plane K)} (sub : S ⊆ P)
    (size : P.card ≤ 20000*S.card) (hd : (distances P).card ≤ C * P.card) :
    (distances S).card ≤ C*20000*S.card := by
  rw [mul_assoc]
  refine le_trans (card_le_card ?_) (hd.trans (Nat.mul_le_mul_left _ size))
  intro a ha
  obtain ⟨hne,h⟩ := mem_erase.mp ha
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  exact mem_erase.mpr ⟨hne,mem_image.mpr ⟨e,mem_product.mpr
    ⟨sub (mem_product.mp he).1,sub (mem_product.mp he).2⟩,rfl⟩⟩

theorem step_of_balanced (pools : PoolInput) (balanced : BalancedInput) : StepInput := by
  intro C b H hH
  obtain ⟨L,M,m,ready⟩ := pools (C*20000) b (2*H) (by positivity)
  obtain ⟨B,D,r,n,split⟩ := balanced C b M (2*H*(L+1)) (by positivity)
  refine ⟨L*B,D,r,n+20000*m,?_⟩
  intro K hK P hn hp hd
  let _ : NumberField (complexField K) := complexField_numberField hK
  intro _ S sub size
  obtain ⟨U,good,loss,cover⟩ := ready K hK S (by omega) (sub_proper hp sub)
    (sub_lengths sub size hd)
  choose! E es el I il steps using fun i (hi : i < L) =>
    split K hK P (by omega) hp hd (U i) ((good i hi).1.trans sub)
      (by have := (good i hi).2; omega)
  let X := (range L).biUnion fun i => S \ U i
  let Y := (range L).biUnion E
  have Xsub : X ⊆ P := by
    intro x hx
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
    exact sub (mem_sdiff.mp h).1
  have Ysub : Y ⊆ P := by
    intro x hx
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hx
    exact es i (mem_range.mp hi) h
  have yl : Y.card * (2*H) ≤ P.card := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos L)
    rw [mul_assoc]
    refine (Nat.mul_le_mul_right _ (card_biUnion_le)).trans ?_
    rw [sum_mul]
    refine (sum_le_sum (s := range L) (fun i hi => el i (mem_range.mp hi))).trans ?_
    rw [sum_const,smul_eq_mul,card_range,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_succ L)
  refine ⟨X ∪ Y,union_subset Xsub Ysub,?_,(range L).biUnion I,?_,?_⟩
  · have xl : X.card * (2*H) ≤ P.card := loss.trans (card_le_card sub)
    refine (Nat.mul_le_mul_right _ (card_union_le _ _)).trans ?_
    linarith only [xl,yl]
  · exact card_biUnion_le.trans ((sum_le_sum fun i hi => il i (mem_range.mp hi)).trans_eq
      (by rw [sum_const,smul_eq_mul,card_range]))
  intro p hchar
  obtain ⟨i,hi,hbal⟩ := cover p
  have hir := mem_range.mpr hi
  have lift : I i ⊆ (range L).biUnion I := fun _ h => mem_biUnion.mpr ⟨i,hir,h⟩
  have keep (x) (hx : x ∈ S) (he : x ∉ X ∪ Y) : x ∈ U i ∧ x ∉ E i :=
    ⟨Classical.byContradiction fun h => he (mem_union_left _ (mem_biUnion.mpr
      ⟨i,hir,mem_sdiff.mpr ⟨hx,h⟩⟩)),fun h =>
        he (mem_union_right _ (mem_biUnion.mpr ⟨i,hir,h⟩))⟩
  intro x hx he
  obtain ⟨u,v⟩ := keep x hx he
  obtain ⟨T,ht,ts,xt,stop,cut⟩ := steps i hi p hchar hbal x u v
  have us := (good i hi).1
  refine ⟨T,lift ht,ts.trans us,xt,?_,?_⟩
  · rcases stop with h|h|⟨a,ha,c,hc,layer⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    exact Or.inr (Or.inr ⟨a,us ha,c,us hc,layer⟩)
  intro z hz ze zt
  obtain ⟨zu,zv⟩ := keep z hz ze
  exact (cut z zu zv zt).mono lift

#print axioms step_of_balanced

end Erdos657.Lower.LocalSites
