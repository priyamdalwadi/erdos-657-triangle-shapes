import SpecBound

/-!
# Orthogonal modes on a regular chart

The label count and pinned injectivity come from the ambient proper
set. Neither a limit argument nor a hypothesis on the angles of the
embedded motions is required.
-/

noncomputable section
namespace Erdos657.Velocity
open Finset Derivative Rigidity Perturb
open scoped Classical

variable {J : Type*} {I : Finset J}
  {C : ℕ} {P G : Finset Core.Point} {o e : G} {U : Finset G} {R α κ τ : ℝ}
  {X : G → Vec} {V : J → G → Vec}

theorem chart_mode_count (hp : Reduction.Proper P)
    (hd : (Shapes.distances P).card ≤ C * P.card)
    (sub : G ⊆ P) (hg : 7 * P.card ≤ 8 * G.card) (he : e ≠ o)
    (size : 8 * Uᶜ.card < G.card) (hx : Core.Normalized U R X)
    (reg : Regular U (Core.array o e) X α κ) (hk : 0 < κ)
    (frame : VelocityFrame U I V) (cent : ∀ i ∈ I, Centered U (V i))
    (ortho : ∀ i ∈ I, Orthogonal U X (V i)) (ht : τ^2 ≤ 2*κ)
    (small : ∀ i ∈ I, Defect U (label (Core.array o e)) X (V i) τ) :
    I.card * κ ≤ 32 * (2 * (C : ℝ) + 1) * R^2 := by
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
  have hn := card_pos.mp pos
  apply frame.count_defect hn hx (regular_coercive hn hk reg) pin
    (fun x _ y _ => Core.d_symm x y) count lab cent (fun i hi => (ortho i hi).2) ht
  intro i hi x h y k z l w m eq
  exact small i hi x h y k z l w m ((Core.split_eq he x y z w).mpr eq)

#print axioms chart_mode_count

end Erdos657.Velocity
