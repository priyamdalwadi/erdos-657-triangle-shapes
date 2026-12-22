import DriveNextVelocity

/-!
# Relative degree from a finite code and finitely many measured values
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}

variable {Y Z W : ι → Vec} {S : Finset Λ} {A C α : ℝ}


theorem relative_degree_fixed {Q : ι → Core.Point} [Finite ι] (T : Finset (Core.SplitField Q))
    {B : Type} [Fintype B] (code : Core.Image Q → B)
    (inj : ∀ f g : Core.Image Q, code f = code g → (∀ z ∈ T, f z = z.val) →
      (∀ z ∈ T, g z = z.val) → f = g) :
    let F := IntermediateField.adjoin ℚ (T : Set (Core.SplitField Q))
    FiniteDimensional F (Core.SplitField Q) ∧ Module.finrank F (Core.SplitField Q) ≤ Fintype.card B := by
  intro F
  let K := Core.SplitField Q
  let emb : F →ₐ[ℚ] ℂ := K.val.comp F.val
  let : Algebra F ℂ := emb.toRingHom.toAlgebra
  let : IsScalarTower ℚ F ℂ := IsScalarTower.of_algebraMap_eq (fun x => (emb.commutes x).symm)
  let f₀ : K →ₐ[F] ℂ := { K.val.toRingHom with commutes' := fun _ => rfl }
  have gen : IntermediateField.adjoin F (coordinates (Core.split Q)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin ℚ (coordinates (Core.split Q)) := by
      rw [Core.split_generates]
      trivial
    let L := IntermediateField.adjoin F (coordinates (Core.split Q))
    refine IntermediateField.adjoin_induction ℚ (p := fun y _ => y ∈ L)
      (fun _ hy => IntermediateField.subset_adjoin F _ hy) ?_
      (fun _ _ _ _ => L.add_mem) (fun _ _ => L.inv_mem) (fun _ _ _ _ => L.mul_mem) hx
    intro y
    exact L.algebraMap_mem (algebraMap ℚ F y)
  have fin : (coordinates (Core.split Q)).Finite :=
    (Set.finite_range _).union (Set.finite_range _)
  refine degree_of_embedding_code fin gen f₀ (fun f => code (f.restrictScalars ℚ)) ?_
  intro f g eq
  have e := inj _ _ eq (by
    intro z hz
    let u : F := ⟨z,IntermediateField.subset_adjoin ℚ _ hz⟩
    exact f.commutes u) (by
    intro z hz
    let u : F := ⟨z,IntermediateField.subset_adjoin ℚ _ hz⟩
    exact g.commutes u)
  exact AlgHom.ext fun x => DFunLike.congr_fun e x

theorem relative_degree {Q : ι → Core.Point} [Finite ι] (T : Finset (Core.SplitField Q))
    {B : Type} [Fintype B] (code : Core.Image Q → B)
    (inj : ∀ f g : Core.Image Q, code f = code g → (∀ z ∈ T, f z = g z) → f = g) :
    let F := IntermediateField.adjoin ℚ (T : Set (Core.SplitField Q))
    FiniteDimensional F (Core.SplitField Q) ∧ Module.finrank F (Core.SplitField Q) ≤ Fintype.card B := by
  exact relative_degree_fixed T code
    (fun f g eq hf hg => inj f g eq (fun z hz => (hf z hz).trans (hg z hz).symm))

#print axioms relative_degree_fixed
#print axioms relative_degree
end Erdos657.Velocity.Flux
