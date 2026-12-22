import VFlowRatio

/-!
# Two pinned rows suffice for the scalar criterion
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}

variable {Y Z W : ι → Vec} {S : Finset Λ} {A C α : ℝ}

open Core Polynomial

private def orderTag (x y : ℂ) := (decide (x.re ≤ y.re),decide (x.im ≤ y.im))

private theorem order_unique {a b c d : ℂ} (p : a*b = c*d) (q : (a-1)*(b-1) = (c-1)*(d-1))
    (tag : orderTag a b = orderTag c d) : a = c ∧ b = d := by
  have s : a + b = c + d := by linear_combination p - q
  have u : (a - c) * (a - d) = 0 := by linear_combination a * s - p
  rcases mul_eq_zero.mp u with h|h
  · have e := sub_eq_zero.mp h
    rw [e] at s
    exact ⟨e,add_left_cancel s⟩
  have ad := sub_eq_zero.mp h
  rw [ad,add_comm c d] at s
  have bc := add_left_cancel s
  rw [ad,bc] at tag
  simp only [orderTag,Prod.mk.injEq,decide_eq_decide] at tag
  have eq : d = c := by
    apply Complex.ext
    · rcases le_total d.re c.re with u|u
      · exact le_antisymm u (tag.1.mp u)
      · exact le_antisymm (tag.1.mpr u) u
    · rcases le_total d.im c.im with u|u
      · exact le_antisymm u (tag.2.mp u)
      · exact le_antisymm (tag.2.mpr u) u
  exact ⟨ad.trans eq,bc.trans eq.symm⟩

def PinBound : Prop :=
  ∀ C : ℕ, ∃ b n₀ : ℕ, 0 < b ∧ ∀ P : Finset Point, n₀ ≤ P.card →
    Reduction.Proper P → (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card →
    Selection.RichRows Core.d (Selection.cutoff C P.card) G →
    ∃ o e : G, e ≠ o ∧ ∀ i j : G, j = o ∨ j = e → ∃ p : Polynomial ℚ,
      p ≠ 0 ∧ p.natDegree ≤ b ∧ aeval (Core.d i j / Core.d e o) p = 0

theorem scalar_of_pins (h : PinBound) : ScalarImages := by
  intro C
  obtain ⟨b,n₀,hb,get⟩ := h C
  let J := Fin b × Fin b × Bool × Bool
  have pos : 0 < Fintype.card (J × J) := by
    simp only [J,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    positivity
  refine ⟨Fintype.card (J × J),n₀,pos,?_⟩
  intro P hn hp hd G sub big rich
  obtain ⟨o,e,he,rule⟩ := get P hn hp hd G sub big rich
  let Q := Core.array o e
  have ho : Q o = (0,0) := Core.frame_zero _ _
  have he' : Q e = (1,0) := Core.frame_one (fun eq => he (Subtype.ext eq))
  have atPin (i j : G) (hj : j = o ∨ j = e) : ∃ p : Polynomial ℚ, p ≠ 0 ∧ p.natDegree ≤ b ∧
      aeval (Core.d (Q i) (Q j)) p = 0 := by
    have nz : Core.d e o ≠ 0 := Core.d_ne (fun a => he (Subtype.ext a))
    have r : Core.d (Q i) (Q j) = _ := (eq_div_iff nz).mpr (Core.scale he i j)
    rw [r]
    exact rule i j hj
  have pick (i : G) : ∃ code : Image Q → J, ∀ f g, code f = code g →
      f (split Q i).1 = g (split Q i).1 ∧ f (split Q i).2 = g (split Q i).2 := by
    obtain ⟨a,ha⟩ := code_of_root i o (atPin i o (.inl rfl))
    obtain ⟨c,hc⟩ := code_of_root i e (atPin i e (.inr rfl))
    refine ⟨fun f => (a f,c f,orderTag (f (split Q i).1) (f (split Q i).2)),?_⟩
    intro f g eq
    apply order_unique
    · simpa only [distSq,split_zero ho,sub_zero,map_mul] using ha f g (congrArg Prod.fst eq)
    · simpa only [distSq,split_one he',map_mul,map_sub,map_one] using
        hc f g (congrArg (fun z : J => z.2.1) eq)
    exact congrArg (fun z : J => z.2.2) eq
  choose code test using pick
  refine ⟨o,e,he,?_⟩
  intro i j
  refine ⟨fun f => Fintype.equivFin (J × J) (code i f,code j f),?_⟩
  intro f g eq
  have u := (Fintype.equivFin (J × J)).injective eq
  obtain ⟨a,c⟩ := test i f g (congrArg Prod.fst u)
  obtain ⟨s,t⟩ := test j f g (congrArg Prod.snd u)
  change f (distSq (split Q i) (split Q j)) = g (distSq (split Q i) (split Q j))
  simp only [distSq,map_mul,map_sub,a,c,s,t]

theorem core_of_pins (pack : Core.Packing) (charts : RegularCharts)
    (h : PinBound) : Reduction.CoreReduction := core_of_scalar pack charts (scalar_of_pins h)

#print axioms core_of_pins
end Erdos657.Velocity.Flux
