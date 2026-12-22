import DriveNextFrame

/-!
# A bounded number of true class labels generates the framed field up to algebraicity

Both the cardinality bound and the choice of sample are independent of the
base subfield that contains the sampled values.
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}


theorem sampled_field (C : ℕ) (R α κ : ℝ) (hk : 0 < κ) :
    ∃ k : ℕ, ∀ P : Finset Core.Point, Reduction.Proper P → (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card → ∀ o e : G, e ≠ o →
    ∀ U : Finset G, 8 * Uᶜ.card < G.card →
    let Q := Core.array o e
    Anchored (Core.split Q) U → ∀ (f : Core.Image Q) (s t : Vec), s.1 * s.2 ≠ 0 →
    Core.Normalized U R (Core.row Q f s t) → Regular U Q (Core.row Q f s t) α κ →
    ∃ B : Finset ℂ, B.card ≤ k ∧
      (∀ z ∈ B, ∃ i ∈ U, ∃ j ∈ U, f (distSq (Core.split Q i) (Core.split Q j)) = z) ∧
      ∀ K : Subfield ℂ, (∀ z ∈ B, z ∈ K) →
        ∃ F : IntermediateField K ℂ, FiniteDimensional K F ∧ ∀ z, f z ∈ F := by
  let c := 2*(C:ℝ)+1
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨k,sk⟩ := exists_nat_gt (4*c^2*(32*R^2)^2 / (κ/2)^2)
  have pk : 0 < k := Nat.cast_pos.mp ((by positivity :
    0 ≤ 4*c^2*(32*R^2)^2 / (κ/2)^2).trans_lt sk)
  have sk' := ((div_lt_iff₀ (by positivity : 0 < (κ/2)^2)).mp sk).le
  refine ⟨k,?_⟩
  intro P hp hd G sub big o e he U size Q ha f s t hs hx reg
  have pos : 0 < U.card := by
    rw [card_compl,Fintype.card_coe] at size
    omega
  let D := insert 0 (Shapes.distances P)
  let d := fun x y : G => Core.d x y
  have count : (D.card : ℝ) ≤ (2 * (C : ℝ) + 1) * U.card := by
    have hs : P.card ≤ 2 * U.card := by
      rw [card_compl,Fintype.card_coe] at size
      omega
    have h : D.card ≤ (2 * C + 1) * U.card := by
      have h₁ : D.card ≤ (Shapes.distances P).card + 1 := card_insert_le _ _
      have h₂ := Nat.mul_le_mul_left C hs
      rw [show (2 * C + 1) * U.card = C * (2 * U.card) + U.card by ring]
      omega
    exact_mod_cast h
  have pin (x) (_ : x ∈ U) : Set.InjOn (d x) U := by
    intro y _ z _ h
    exact Subtype.ext (Core.pin_inj hp (sub x.2) (sub y.2) (sub z.2) h)
  have lab (x) (_ : x ∈ U) (y) (_ : y ∈ U) : d x y ∈ D := by
    by_cases h : d x y = 0
    · exact mem_insert.mpr (.inl h)
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨h,mem_image.mpr
      ⟨(x.val,y.val),mem_product.mpr ⟨sub x.2,sub y.2⟩,rfl⟩⟩))
  have hu := card_pos.mp pos
  obtain ⟨S,_,b,test⟩ := exact_probes hu hx pin (fun x _ y _ => Core.d_symm x y)
    hc.le count hk lab (regular_coercive hu hk reg) pk sk'
  let z := fun i j => f (distSq (Core.split Q i) (Core.split Q j))
  have factor (r : ℝ) : ∃ w : ℂ, ∀ i ∈ U, ∀ j ∈ U, d i j = r → z i j = w := by
    by_cases h : ∃ i ∈ U, ∃ j ∈ U, d i j = r
    · obtain ⟨i,_,j,_,eq⟩ := h
      exact ⟨z i j,fun u _ v _ h => congrArg f ((Core.split_eq he u v i j).mpr (h.trans eq.symm))⟩
    exact ⟨0,fun i hi j hj e => False.elim (h ⟨i,hi,j,hj,e⟩)⟩
  choose w hw using factor
  let T := S.filter fun r => ∃ i ∈ U, ∃ j ∈ U, d i j = r
  refine ⟨T.image w,card_image_le.trans ((card_le_card (filter_subset _ _)).trans b),?_,?_⟩
  · intro u h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    obtain ⟨i,hi,j,hj,e⟩ := (mem_filter.mp hr).2
    exact ⟨i,hi,j,hj,hw r i hi j hj e⟩
  intro K hK
  have ho : Q o = (0,0) := Core.frame_zero _ _
  have he' : Q e = (1,0) := Core.frame_one (fun eq => he (Subtype.ext eq))
  refine finite_frame ho he' hs ha (inv_ne_zero hs) (finite_chart hu hx test ?_ K _
    (inv_ne_zero hs) ?_)
  · intro i hi j hj u hu v hv eq
    have e : distSq (Core.split Q i) (Core.split Q j) = distSq (Core.split Q u) (Core.split Q v) :=
      (Core.split_eq he i j u v).mpr eq
    simp only [Core.row,Function.comp_apply,distSq_normalize,e]
  intro i hi j hj h
  simp only [Core.row,Function.comp_apply,distSq_normalize,inv_mul_cancel_left₀ hs]
  exact hK _ (mem_image.mpr ⟨d i j,mem_filter.mpr ⟨h,i,hi,j,hj,rfl⟩,(hw _ i hi j hj rfl).symm⟩)

#print axioms sampled_field
end Erdos657.Velocity.Flux
