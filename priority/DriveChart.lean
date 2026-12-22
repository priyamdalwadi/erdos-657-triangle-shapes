import DriveSignal

/-!
# Simultaneous detection on a regular chart

The chosen labels come from the original real point set and the
quantitative thresholds do not depend on its cardinality. The input
uses the comparison relation of the framed array.
-/

noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}


theorem chart_detectors (C : ℕ) (R α κ : ℝ) (ha : 0 < α) (hk : 0 < κ) :
    ∃ (k : ℕ) (θ μ ε : ℝ), 0 < θ ∧ 0 < μ ∧ 0 < ε ∧
    ∀ P : Finset Core.Point, Reduction.Proper P → (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card → ∀ o e : G, e ≠ o →
    ∀ U : Finset G, 8 * Uᶜ.card < G.card → ∀ X : G → Vec,
    Core.Normalized U R X → Regular U (Core.array o e) X α κ →
    ∃ S ⊆ Shapes.distances P, S.card ≤ k ∧
      (∀ r ∈ S, θ * U.card < (fiber U (fun x y => Core.d x y) r).card) ∧
      ∀ V, Centered U V → Orthogonal U X V → meanEnergy U V = 1 →
        Defect U (label (Core.array o e)) X V ε →
        ∃ r ∈ S, ∀ p ∈ fiber U (fun x y => Core.d x y) r, μ < ‖variation X V p.1 p.2‖ := by
  obtain ⟨k,θ,μ,ε,hθ,hμ,hε,get⟩ := rich_detectors (2*(C:ℝ)+1) _ R κ
    (by positivity) (rowCap_large R α κ) hk
  refine ⟨k,θ,μ,ε,hθ,hμ,hε,?_⟩
  intro P hp hd G sub big o e he U size X hx reg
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
  have c := chart_control hp sub he hu ha hk hx reg
  obtain ⟨S,hS,b,many,sense⟩ := get c hx (regular_coercive hu hk reg) pin
    (fun x _ y _ => Core.d_symm x y) count lab
  refine ⟨S.erase 0,?_,(card_le_card (erase_subset _ _)).trans b,
    fun r h => many _ (mem_erase.mp h).2,?_⟩
  · intro r hr
    obtain ⟨ne,hr⟩ := mem_erase.mp hr
    exact (mem_insert.mp (hS hr)).resolve_left ne
  intro V cent ortho one sv
  have small : Defect U d X V ε :=
    fun i hi j hj a ha b hb eq => sv i hi j hj a ha b hb ((Core.split_eq he i j a b).mpr eq)
  obtain ⟨r,hr,detected⟩ := sense V cent ortho one small
  refine ⟨r,mem_erase.mpr ⟨?_,hr⟩,detected⟩
  intro z
  obtain ⟨x,hx⟩ := hu
  have p : (x,x) ∈ fiber U d r :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hx,hx⟩,(Core.d_self _).trans z.symm⟩
  have a := detected _ p
  simp [variation] at a
  exact (not_lt_of_ge hμ.le) a

#print axioms chart_detectors

end Erdos657.Velocity.Flux
