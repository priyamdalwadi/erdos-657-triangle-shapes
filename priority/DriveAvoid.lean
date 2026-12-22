import DriveChart

/-!
# Detection by a bounded number of edges avoiding a prescribed set

Because each label class is a matching, a bounded list of rich
classes admits simultaneous representatives away from any small
exceptional set of sites. The representatives can be chosen before
the velocity is known.
-/

noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}


theorem fiber_avoid [DecidableEq ι] (pin : ∀ x ∈ U, Set.InjOn (d x) U)
    (symm : ∀ x ∈ U, ∀ y ∈ U, d x y = d y x)
    {r : Λ} (W : Finset ι) (big : 2 * W.card < (fiber U d r).card) :
    ∃ p ∈ fiber U d r, p ∈ (U \ W) ×ˢ (U \ W) := by
  let S := fiber U d r
  let A := S.filter fun p => p.1 ∈ W
  let B := S.filter fun p => p.2 ∈ W
  have first (p) (hp : p ∈ S) : p.1 ∈ U := (mem_product.mp (mem_filter.mp hp).1).1
  have second (p) (hp : p ∈ S) : p.2 ∈ U := (mem_product.mp (mem_filter.mp hp).1).2
  have a : A.card ≤ W.card := by
    refine card_le_card_of_injOn (fun p : ι × ι => p.1) (fun _ h => (mem_filter.mp h).2) ?_
    intro p hp q hq eq
    have m := (mem_filter.mp hp).1
    have n := (mem_filter.mp hq).1
    refine Prod.ext eq (pin _ (first _ m) (second _ m) (second _ n) ?_)
    change p.1 = q.1 at eq
    rw [(mem_filter.mp m).2,eq,(mem_filter.mp n).2]
  have b : B.card ≤ W.card := by
    refine card_le_card_of_injOn (fun p : ι × ι => p.2) (fun _ h => (mem_filter.mp h).2) ?_
    intro p hp q hq eq
    have m := (mem_filter.mp hp).1
    have n := (mem_filter.mp hq).1
    refine Prod.ext (pin _ (second _ m) (first _ m) (first _ n) ?_) eq
    change p.2 = q.2 at eq
    rw [symm _ (second _ m) _ (first _ m),symm _ (second _ m) _ (first _ n),
      (mem_filter.mp m).2,eq,(mem_filter.mp n).2]
  by_contra! fail
  have sub : S ⊆ A ∪ B := by
    intro p hp
    by_cases u : p.1 ∈ W
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,u⟩)
    have v : p.2 ∈ W := by
      by_contra w
      exact fail p hp (mem_product.mpr ⟨mem_sdiff.mpr ⟨first _ hp,u⟩,
        mem_sdiff.mpr ⟨second _ hp,w⟩⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,v⟩)
  have bad := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add a b))
  rw [two_mul] at big
  exact (not_le_of_gt big) bad

theorem chart_tests (C : ℕ) (R α κ : ℝ) (ha : 0 < α) (hk : 0 < κ) :
    ∃ (k : ℕ) (θ μ ε : ℝ), 0 < θ ∧ 0 < μ ∧ 0 < ε ∧
    ∀ P : Finset Core.Point, Reduction.Proper P → (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card → ∀ o e : G, e ≠ o →
    ∀ U : Finset G, 8 * Uᶜ.card < G.card → ∀ X : G → Vec,
    Core.Normalized U R X → Regular U (Core.array o e) X α κ →
    ∀ W : Finset G, 2 * (W.card : ℝ) ≤ θ * U.card →
    ∃ E ⊆ (U \ W) ×ˢ (U \ W), E.card ≤ k ∧
      ∀ V, Centered U V → Orthogonal U X V → meanEnergy U V = 1 →
        Defect U (label (Core.array o e)) X V ε →
        ∃ p ∈ E, μ < ‖variation X V p.1 p.2‖ := by
  obtain ⟨k,θ,μ,ε,hθ,hμ,hε,get⟩ := chart_detectors C R α κ ha hk
  refine ⟨k,θ,μ,ε,hθ,hμ,hε,?_⟩
  intro P hp hd G sub big o e he U size X hx reg W hw
  obtain ⟨S,_,c,many,sense⟩ := get P hp hd G sub big o e he U size X hx reg
  let d (x y : G) := Core.d x y
  have pin (x) (_ : x ∈ U) : Set.InjOn (d x) U := by
    intro y _ z _ h
    exact Subtype.ext (Core.pin_inj hp (sub x.2) (sub y.2) (sub z.2) h)
  have pick (r) (hr : r ∈ S) :
      ∃ p ∈ fiber U d r, p ∈ (U \ W) ×ˢ (U \ W) :=
    fiber_avoid pin (fun x _ y _ => Core.d_symm x y) W (by exact_mod_cast hw.trans_lt (many r hr))
  let _ : Nonempty G := ⟨o⟩
  choose! p h f using pick
  refine ⟨S.image p,image_subset_iff.mpr f,card_image_le.trans c,?_⟩
  intro V cent ortho one sv
  obtain ⟨r,hr,a⟩ := sense V cent ortho one sv
  exact ⟨p r,mem_image_of_mem _ hr,a _ (h r hr)⟩

#print axioms chart_tests

end Erdos657.Velocity.Flux
