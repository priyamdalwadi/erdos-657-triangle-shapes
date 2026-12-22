import FluxLocal

/-!
# Uniform local progress suffices for the velocity gap
-/

noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

def LocalProgress : Prop :=
  ∀ C : ℕ, ∀ R α κ : ℝ, 0 < α → 0 < κ → ∃ n₀ : ℕ, ∃ ε : ℝ, 0 < ε ∧
    ∀ P : Finset Core.Point, n₀ ≤ P.card → Reduction.Proper P →
    (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card →
    Selection.RichRows Core.d (Selection.cutoff C P.card) G → ∀ o e : G, e ≠ o →
    ∀ U : Finset G, 8 * Uᶜ.card < G.card → 2 * Uᶜ.card < Selection.cutoff C P.card →
    let Q := Core.array o e
    ∀ (f : Core.Image Q) (s t : Vec),
    let X := Core.row Q f s t
    Core.Normalized U R X → Regular U Q X α κ →
    Progress U (insert 0 (Shapes.distances P)) (fun x y => Core.d x y) X (κ / (4*(2*(C:ℝ)+1))) ε


theorem decay_of_progress (h : LocalProgress) : UniformDecay := by
  intro C R α κ ha hk
  obtain ⟨N,ε,heps,prog⟩ := h C R α κ ha hk
  obtain ⟨K,hK⟩ := exists_nat_gt (32*R^2 / ε)
  refine ⟨N,K,?_⟩
  intro P hn hp hd G sub big rich o e he U size cut Q f s t X hx reg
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
  have g := prog P hn hp hd G sub big rich o e he U size cut f s t hx reg
  apply Progress.decay g (card_pos.mp pos) hx pin (fun x _ y _ => Core.d_symm x y)
    (by positivity) ((div_lt_iff₀ heps).mp hK).le count
  have pos' : 0 < 2*(C:ℝ)+1 := by positivity
  apply le_of_eq
  field_simp

theorem velocity_of_progress (h : LocalProgress) : VelocityRigidity :=
  velocity_of_decay (decay_of_progress h)

#print axioms velocity_of_progress

end Erdos657.Velocity.Flux
