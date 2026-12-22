import DriveBridge

/-!
# A rich-class criterion for velocity rigidity

There is no requirement on the updates of small classes in this input.
-/

noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}

def RichDecay : Prop :=
  ∀ C : ℕ, ∀ R α κ : ℝ, 0 < α → 0 < κ → ∀ θ : ℝ, 0 < θ → ∃ n₀ : ℕ, ∃ K : ℕ,
    ∀ P : Finset Core.Point, n₀ ≤ P.card → Reduction.Proper P →
    (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card →
    Selection.RichRows Core.d (Selection.cutoff C P.card) G → ∀ o e : G, e ≠ o →
    ∀ U : Finset G, 8 * Uᶜ.card < G.card → 2 * Uᶜ.card < Selection.cutoff C P.card →
    let Q := Core.array o e
    ∀ (f : Core.Image Q) (s t : Vec),
    let X := Core.row Q f s t
    Core.Normalized U R X → Regular U Q X α κ →
    let d := fun x y : G => Core.d x y
    Decay U (largeLabels U (insert 0 (Shapes.distances P)) d θ) d X (κ/2) K


theorem uniform_of_rich (h : RichDecay) : UniformDecay := by
  intro C R α κ ha hk
  let η := κ / (8 * (2 * (C:ℝ) + 1))
  have heps : 0 < η := by unfold η; positivity
  obtain ⟨θ,hθ,rare⟩ := rare_cutoff _ R (rowCap_large R α κ) heps
  obtain ⟨N,K,rich'⟩ := h C R α κ ha hk θ hθ
  refine ⟨N,K+1,?_⟩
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
  have hu := card_pos.mp pos
  have c := chart_control hp sub he hu ha hk hx reg
  have b := rare c hx pin (fun x _ y _ => Core.d_symm x y)
  have cost : (2 * (C:ℝ) + 1) * η ≤ κ / 8 := by
    have q : 0 < 2 * (C:ℝ) + 1 := by positivity
    unfold η
    apply le_of_eq
    field_simp
  exact assemble_decay hu count heps.le cost b
    (rich' P hn hp hd G sub big rich o e he U size cut f s t hx reg)

theorem velocity_of_rich (h : RichDecay) : VelocityRigidity :=
  velocity_of_decay (uniform_of_rich h)

#print axioms uniform_of_rich
#print axioms velocity_of_rich

end Erdos657.Velocity.Flux
