import BranchStep

/-!
# Building common regions from a bounded refinement tree

The tree of populations and the discarded set are chosen before the prime.
For a particular prime we descend through a child only when the alternative
region is neither small nor terminal. A descent appends a strictly smaller
radius and preserves all preceding exterior layers.
-/
noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

section Scope

variable {K : Subfield ℝ} [NumberField (complexField K)]
  {P S T E : Finset (Plane K)} {I J : Finset (Finset (Plane K))}
  {p : Prime K} {d : ℕ → ℕ} {k C : ℕ}

theorem Layer.restrict {r : ℤᵐ⁰} {D : ℕ}
    (h : Layer P S p D r) (sub : T ⊆ S) : Layer P T p D r := by
  refine ⟨h.1,fun x hx y hy => h.2.1 x (sub hx) y (sub hy),?_⟩
  refine h.2.2.trans (Nat.mul_le_mul_right D (card_le_card ?_))
  intro x hx
  obtain ⟨hx,e⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,fun y hy => e y (sub hy)⟩

theorem Trace.extend (h : Trace P S p d k) (child : Child P S T p (d k)) (sub : T ⊆ S) :
    Trace P T p d (k+1) := by
  obtain ⟨r,layer,dec⟩ := h
  obtain ⟨x,hx,y,hy,new⟩ := child
  refine ⟨fun i => if i = k then radius p (x-y) else r i,?_,?_⟩
  · intro i hi
    dsimp only
    split_ifs with e
    · subst i
      exact new
    exact (layer i (by omega)).restrict sub
  intro i j hij hj
  have hi : i < k := by omega
  simp only [hi.ne,↓reduceIte]
  split_ifs with e
  · exact (layer i hi).2.1 x hx y hy
  exact dec i j hij (by omega)

theorem Cut.mono {x z : Plane K} (h : Cut I p x z) (sub : I ⊆ J) : Cut J p x z := by
  have lift (f : Plane K → ℤᵐ⁰) : distinctRegions I f x z → distinctRegions J f x z := by
    rintro ⟨⟨A,hA,hx,ha⟩,⟨B,hB,hz,hb⟩⟩
    exact ⟨⟨A,sub hA,hx,ha⟩,⟨B,sub hB,hz,hb⟩⟩
  exact Or.imp (lift _) (lift _) h

def Scoped (P S E : Finset (Plane K)) (I : Finset (Finset (Plane K)))
    (p : Prime K) (C : ℕ) : Prop :=
  ∀ x ∈ S, x ∉ E → ∃ T ∈ I, T ⊆ S ∧ x ∈ T ∧
    (20000*T.card ≤ P.card ∨ Terminal T p C 20000) ∧
    ∀ z ∈ S, z ∉ E → z ∉ T → Cut I p x z

theorem Scoped.regional (h : Scoped P P E I p C) {x : Plane K} (hx : x ∈ P) (he : x ∉ E) :
    Regional P E I p x C := h x hx he

theorem Scoped.small (h : 20000*S.card ≤ P.card) : Scoped P S ∅ {S} p C := by
  intro x hx _
  exact ⟨S,mem_singleton_self _,Subset.rfl,hx,Or.inl h,fun _ hz _ he => (he hz).elim⟩

theorem Step.assemble (step : Step P S E I p C (d k)) (trace : Trace P S p d k)
    {F : Finset (Plane K) → Finset (Plane K)}
    {A : Finset (Plane K) → Finset (Finset (Plane K))}
    (descend : ∀ T ∈ I, T ⊆ S → Trace P T p d (k+1) → Scoped P T (F T) (A T) p C) :
    Scoped P S (E ∪ I.biUnion F) (I ∪ I.biUnion A) p C := by
  have root : I ⊆ I ∪ I.biUnion A := fun _ h => mem_union_left _ h
  have old {x : Plane K} (h : x ∉ E ∪ I.biUnion F) : x ∉ E :=
    fun hx => h (mem_union_left _ hx)
  intro x hx he
  obtain ⟨T,hT,sub,hx',stop,sep⟩ := step x hx (old he)
  have cut : ∀ z ∈ S, z ∉ E ∪ I.biUnion F → z ∉ T → Cut (I ∪ I.biUnion A) p x z :=
    fun z hz hz' hz'' => (sep z hz (old hz') hz'').mono root
  rcases stop with small|term|child
  · exact ⟨T,root hT,sub,hx',Or.inl small,cut⟩
  · exact ⟨T,root hT,sub,hx',Or.inr term,cut⟩
  have inside {z : Plane K} (h : z ∉ E ∪ I.biUnion F) : z ∉ F T :=
    fun h' => h (mem_union_right _ (mem_biUnion.mpr ⟨T,hT,h'⟩))
  have lift : A T ⊆ I ∪ I.biUnion A :=
    fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨T,hT,h⟩)
  obtain ⟨V,hV,sub',hx'',last,sep'⟩ :=
    descend T hT sub (trace.extend child sub) x hx' (inside he)
  refine ⟨V,lift hV,sub'.trans sub,hx'',last,?_⟩
  intro z hz hz' hz''
  by_cases h : z ∈ T
  · exact (sep' z h (inside hz') hz'').mono lift
  exact cut z hz hz' h

end Scope

section Budgets

variable {α β : Type*} {E : Finset α} {I : Finset β} {F : β → Finset α}
  {M H B n : ℕ}

private theorem children_bound [DecidableEq α] (hi : I.card ≤ B)
    (hf : ∀ T ∈ I, (F T).card ≤ M) :
    (I.biUnion F).card ≤ B*M := by
  refine card_biUnion_le.trans ((sum_le_sum hf).trans ?_)
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right M hi

private theorem discard_bound [DecidableEq α] (hi : I.card ≤ B)
    (he : E.card * (2*H) ≤ n) (hf : ∀ T ∈ I, (F T).card * (2*H*(B+1)) ≤ n) :
    (E ∪ I.biUnion F).card * H ≤ n := by
  have hsum : (I.biUnion F).card * (2*H*(B+1)) ≤ (B+1) * n := by
    refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
    rw [sum_mul]
    refine (sum_le_sum hf).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hi.trans (Nat.le_succ _))
  have hchild : (I.biUnion F).card * (2*H) ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos B)
    rw [Nat.mul_assoc]
    exact hsum.trans_eq (Nat.mul_comm _ _)
  refine (Nat.mul_le_mul_right _ (card_union_le _ _)).trans ?_
  linarith only [he,hchild]

end Budgets

/-- For every remaining depth there is one uniform bound on the number
of regions. All output sets are selected simultaneously for the primes. -/
theorem tree_bound (H B : ℕ → ℕ) (L k : ℕ) (hk : k ≤ L)
    (bud : ∀ i, H (i+1) = 2 * H i * (B i + 1)) :
    ∃ M : ℕ, ∀ K : Subfield ℝ, ∀ [NumberField (complexField K)]
      (P : Finset (Plane K)) (C r : ℕ) (d : ℕ → ℕ),
    (∀ i < L, ∀ S ⊆ P, P.card ≤ 20000*S.card →
      ∃ E ⊆ P, E.card * (2*H i) ≤ P.card ∧
        ∃ I : Finset (Finset (Plane K)), I.card ≤ B i ∧
          ∀ p : Prime K, r ≤ characteristic (complexField K) p → Step P S E I p C (d i)) →
    (∀ p : Prime K, ∀ T ⊆ P, P.card ≤ 20000*T.card → ¬ Trace P T p d L) →
    ∀ S ⊆ P, ∃ E ⊆ P, E.card * H k ≤ P.card ∧
      ∃ I : Finset (Finset (Plane K)), I.card ≤ M ∧
        ∀ p : Prime K, r ≤ characteristic (complexField K) p →
          Trace P S p d k → Scoped P S E I p C := by
  induction hk using Nat.decreasingInduction with
  | self =>
    refine ⟨1,?_⟩
    intro K inst P C r d _ endTrace S sub
    refine ⟨∅,empty_subset _,by simp,{S},by simp,?_⟩
    intro p _ trace
    exact Scoped.small (le_of_not_ge (fun big => endTrace p S sub big trace))
  | of_succ k hlt ih =>
    obtain ⟨M,recurse⟩ := ih
    refine ⟨B k + B k*M + 1,?_⟩
    intro K inst P C r d steps endTrace S sub
    by_cases stop : 20000*S.card ≤ P.card
    · exact ⟨∅,empty_subset _,by simp,{S},by simp,fun _ _ _ => Scoped.small stop⟩
    obtain ⟨E,hE,cost,I,hI,step⟩ := steps k hlt S sub (le_of_not_ge stop)
    have descendants := recurse K P C r d steps endTrace
    choose F hF rec using fun T : Finset (Plane K) =>
      descendants (T ∩ S) (inter_subset_right.trans sub)
    choose A hA next using fun T => (rec T).2
    refine ⟨E ∪ I.biUnion F,?_,?_,I ∪ I.biUnion A,?_,?_⟩
    · refine union_subset hE ?_
      intro x hx
      obtain ⟨T,_,ht⟩ := mem_biUnion.mp hx
      exact hF T ht
    · refine discard_bound hI cost fun T _ => ?_
      rw [← bud k]
      exact (rec T).1
    · exact (card_union_le _ _).trans ((Nat.add_le_add hI
        (children_bound hI (fun T _ => hA T))).trans (Nat.le_succ _))
    intro p hr trace
    refine (step p hr).assemble trace ?_
    intro T _ hT
    simpa only [inter_eq_left.mpr hT] using next T p hr

#print axioms Trace.extend
#print axioms Step.assemble
#print axioms tree_bound

end Erdos657.Lower.LocalSites
