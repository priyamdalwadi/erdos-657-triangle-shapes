import FluxDecay

/-!
# A direct finite descent criterion on regular charts
-/

noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

def UniformDecay : Prop :=
  ∀ C : ℕ, ∀ R α κ : ℝ, 0 < α → 0 < κ → ∃ n₀ : ℕ, ∃ K : ℕ,
    ∀ P : Finset Core.Point, n₀ ≤ P.card → Reduction.Proper P →
    (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card →
    Selection.RichRows Core.d (Selection.cutoff C P.card) G → ∀ o e : G, e ≠ o →
    ∀ U : Finset G, 8 * Uᶜ.card < G.card → 2 * Uᶜ.card < Selection.cutoff C P.card →
    let Q := Core.array o e
    ∀ (f : Core.Image Q) (s t : Vec),
    let X := Core.row Q f s t
    Core.Normalized U R X → Regular U Q X α κ →
    Decay U (insert 0 (Shapes.distances P)) (fun x y => Core.d x y) X κ K

theorem velocity_of_decay (h : UniformDecay) : VelocityRigidity := by
  intro C R α κ ha hk
  obtain ⟨N,K,cert⟩ := h C R α κ ha hk
  let τ := Real.sqrt (κ / (64*K*(2*(C:ℝ)+1)*R^2+1))
  have ht : 0 < τ := by unfold τ; positivity
  have hs : τ^2 * (64*K*(2*(C:ℝ)+1)*R^2+1) ≤ κ := by
    unfold τ
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  refine ⟨N,τ,ht,?_⟩
  intro P hn hp hd G sub big rich o e he U size cut Q f s t V X hx reg cent orth one sv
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
  have a : Decay U D d X κ K := cert P hn hp hd G sub big rich o e he U size cut f s t hx reg
  have hu := card_pos.mp pos
  apply a.gap hu lab pin (fun x _ y _ => Core.d_symm x y) count hx hk
    (regular_coercive hu hk reg) cent orth one hs
  intro i hi j hj k hq l hl eq
  exact sv i hi j hj k hq l hl ((Core.split_eq he i j k l).mpr eq)

#print axioms velocity_of_decay

end Erdos657.Velocity.Flux
