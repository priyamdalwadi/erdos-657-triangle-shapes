import VFlowExactPredict

/-!
# Dense prediction recovers proportionality on a complete subgraph
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Core Rigidity Derivative
open scoped Classical Pointwise

variable {P G : Finset Point} {o e : G} {W : Finset G}

open PinTest

theorem prediction_recovery (C k : ℕ) :
    ∃ M N : ℕ, ∀ P : Finset Point, N ≤ P.card → Reduction.Proper P →
    (Shapes.distances P).card ≤ C*P.card →
    ∀ G ⊆ P, ∀ o e : G, e ≠ o → ∀ f g : Image (array o e), ∀ A B D U : G → ℂ,
    P.card^2 ≤ k * count G.attach G.attach
      (Predict (frameImage o e f) (frameImage o e g) A B D U) →
    ∃ c : ℂ, c ≠ 0 ∧ P.card^2 ≤ M * (proportional o e g f c).card := by
  let M := k * PinTest.cost k
  obtain ⟨N,test⟩ := no_skew (C*M)
  refine ⟨M^2*2,M*(N+2)+1,?_⟩
  intro P hn hp hd G sub o e he f g A B D U dense
  let R := Predict (frameImage o e f) (frameImage o e g) A B D U
  have cap : count G.attach G.attach R ≤ G.card*P.card := by
    have h (i : G) (_ : i ∈ G.attach) : (neighbors G.attach R i).card ≤ P.card :=
      (card_filter_le _ _).trans (by rw [card_attach]; exact card_le_card sub)
    simpa only [count,sum_const,smul_eq_mul,card_attach] using sum_le_sum h
  have size : P.card ≤ k*G.card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < P.card by omega)
    rw [mul_assoc,← pow_two]
    exact dense.trans (Nat.mul_le_mul_left _ cap)
  have skew (W : Finset G) (big : G.card ≤ PinTest.cost k * W.card) :
      1 < W.card ∧ ∀ a, NoSkew W (frameImage o e a) := by
    have b : P.card ≤ M*W.card := by
      unfold M
      rw [mul_assoc]
      exact size.trans (Nat.mul_le_mul_left _ big)
    have n : N+2 < W.card := by
      by_contra! small
      have := Nat.mul_le_mul_left M small
      omega
    refine ⟨by omega,?_⟩
    apply test P hp G sub o e he _ (by omega)
    rw [mul_assoc]
    exact hd.trans (Nat.mul_le_mul_left _ b)
  have fact : G.attach.card ≤ P.card := by rw [card_attach]; exact card_le_card sub
  have pos : 0 < G.attach.card := card_pos.mpr ⟨o,mem_attach _ _⟩
  obtain ⟨i,j,l,det,W,_,hw,h⟩ := rich_three pos
    ((Nat.pow_le_pow_left fact 2).trans dense) (Y := frameImage o e g) (by
      intro S _ hs
      rw [card_attach] at hs
      exact ((skew S (hs.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))).2 g).spans)
  rw [card_attach] at hw
  obtain ⟨a,b,t,aff⟩ := affine_prediction det h
  obtain ⟨c,nz,big⟩ := affine_scale he f g (skew W hw).1 ((skew W hw).2 f) aff
  refine ⟨c,nz,?_⟩
  have n : P.card ≤ M*W.card := by
    unfold M
    rw [mul_assoc]
    exact size.trans (Nat.mul_le_mul_left _ hw)
  have n' : W.card ≤ 2*(W.card-1) := by have := (skew W hw).1; omega
  calc
    P.card^2 ≤ (M*W.card)^2 := Nat.pow_le_pow_left n _
    _ = M^2*(W.card*W.card) := by ring
    _ ≤ M^2*(W.card*(2*(W.card-1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ n')
    _ = M^2*2*(W.card*(W.card-1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ big

#print axioms prediction_recovery
end Erdos657.Velocity.Flux
