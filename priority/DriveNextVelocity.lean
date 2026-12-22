import DriveNextCore

/-!
# Uniform algebraic restrictions for every row in the velocity problem

Only the one regular row under consideration is needed. There is no
hypothesis that the remaining embeddings admit regular charts.
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}

open Algebra Core

private theorem nonconstant (x : ι → ℂ) (t : ℂ) (hn : U.Nonempty)
    (cent : ∑ i ∈ U, x i = 0) (unit : ∑ i ∈ U, ‖x i‖^2 = U.card)
    (h : ∀ i, x i = t) : False := by
  have pos := (card_pos.mpr hn).ne'
  simp only [h,sum_const,nsmul_eq_mul] at cent unit
  have z := (mul_eq_zero.mp cent).resolve_left (Nat.cast_ne_zero.mpr pos)
  simp [z] at unit
  exact (Nat.cast_ne_zero.mpr pos : (U.card : ℝ) ≠ 0) unit.symm

theorem velocity_fields (C : ℕ) (R α κ : ℝ) (hk : 0 < κ) :
    ∃ k n₀ : ℕ, ∀ P : Finset Core.Point, n₀ ≤ P.card → Reduction.Proper P →
    (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card →
    Selection.RichRows Core.d (Selection.cutoff C P.card) G → ∀ o e : G, e ≠ o →
    ∀ U : Finset G, 8 * Uᶜ.card < G.card → 2 * Uᶜ.card < Selection.cutoff C P.card →
    let Q := Core.array o e
    ∀ (f : Core.Image Q) (s t : Vec),
    let X := Core.row Q f s t
    Core.Normalized U R X → Regular U Q X α κ →
    trdeg ℚ (Core.SplitField Q) ≤ k ∧ trdeg ℚ (Core.realField Q) ≤ k ∧
    ∃ B : Finset ℂ, B.card ≤ k ∧
      (∀ z ∈ B, ∃ i ∈ U, ∃ j ∈ U, f (distSq (Core.split Q i) (Core.split Q j)) = z) ∧
      ∀ K : Subfield ℂ, (∀ z ∈ B, z ∈ K) →
        ∃ F : IntermediateField K ℂ, FiniteDimensional K F ∧ ∀ z, f z ∈ F := by
  obtain ⟨k,get⟩ := sampled_field C R α κ hk
  obtain ⟨n₀,line⟩ := noncollinearity C
  refine ⟨k,n₀,?_⟩
  intro P hn hp hd G sub big rows o e he U size cut Q f s t X hx reg
  have hU : U.Nonempty := by
    rw [card_compl,Fintype.card_coe] at size
    exact card_pos.mp (by omega)
  have hs : s.1 * s.2 ≠ 0 := by
    intro z
    rcases mul_eq_zero.mp z with a | a
    · exact nonconstant (fun i => (X i).1) t.1 hU hx.1 hx.2.2.1
        (fun i => by simp only [X,Core.row,Function.comp_apply,Rigidity.normalize,a,zero_mul,zero_add])
    · exact nonconstant (fun i => (X i).2) t.2 hU hx.2.1 hx.2.2.2.1
        (fun i => by simp only [X,Core.row,Function.comp_apply,Rigidity.normalize,a,zero_mul,zero_add])
  have ha := anchored sub hp he rows size cut (line P hn hp hd G sub big o e he)
  obtain ⟨B,b,reps,h⟩ := get P hp hd G sub big o e he U size ha f s t hs hx reg
  have bound := (trdeg_bound h).trans (Nat.cast_le.mpr b)
  exact ⟨bound,(real_trdeg Q).trans bound,B,b,reps,h⟩

#print axioms velocity_fields
end Erdos657.Velocity.Flux
