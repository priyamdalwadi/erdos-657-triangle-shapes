import VFlowDense

/-!
# A single pivot with many algebraic rich lengths suffices
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Heron Polynomial
open scoped Classical

open Core

def PivotBound : Prop :=
  ∀ C : ℕ, ∃ m k n₀ : ℕ, 0 < m ∧
    ∀ P : Finset Point, n₀ ≤ P.card → Reduction.Proper P →
    (Shapes.distances P).card ≤ C*P.card →
    ∃ x ∈ P, ∃ s : ℝ, 0 < s ∧ ∃ J ⊆ P, P.card ≤ k*J.card ∧
      ∀ y ∈ J, P.card ≤ k*(Selection.edges d P (d x y)).card ∧
        ∃ p : Polynomial ℚ, p ≠ 0 ∧ p.natDegree ≤ m ∧ aeval (s*d x y) p = 0

theorem pivot_count {P J : Finset Point} {x : Point} {k m : ℕ} {s : ℝ}
    (hp : Reduction.Proper P) (hx : x ∈ P) (hs : 0 < s) (sub : J ⊆ P)
    (big : P.card ≤ k*J.card)
    (h : ∀ y ∈ J, P.card ≤ k*(Selection.edges d P (d x y)).card ∧
      ∃ p : Polynomial ℚ, p ≠ 0 ∧ p.natDegree ≤ m ∧ aeval (s*d x y) p = 0) :
    P.card^2 ≤ k^2 * budgetCount P s m := by
  let E := fun y => Selection.edges d P (d x y)
  have dis : (J : Set Point).PairwiseDisjoint E := by
    intro y hy z hz ne
    refine disjoint_left.mpr fun p h₁ h₂ => ne ?_
    exact pin_inj hp hx (sub hy) (sub hz)
      ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  have cnt : (J.biUnion E).card ≤ budgetCount P s m := by
    have eq : budgetCount P s m = ((P ×ˢ P).filter fun p => cheap s m p.1 p.2).card := by
      simp only [budgetCount,card_filter,sum_product]
    rw [eq]
    apply card_le_card
    intro p hp'
    obtain ⟨y,hy,he⟩ := mem_biUnion.mp hp'
    obtain ⟨mem,eq⟩ := mem_filter.mp he
    obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp mem
    obtain ⟨q,nz,cap,root⟩ := (h y hy).2
    have hpos : 0 < d p.1 p.2 := lt_of_le_of_ne
      (by unfold Core.d Heron.sq; positivity) (d_ne ne).symm
    refine mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,mul_pos hs hpos,?_⟩
    rw [eq]
    exact small_of_poly q nz cap root
  rw [card_biUnion dis] at cnt
  calc
    P.card^2 ≤ k*J.card*P.card := by rw [pow_two]; exact Nat.mul_le_mul_right _ big
    _ = k*(∑ _ ∈ J, P.card) := by rw [sum_const,smul_eq_mul,mul_assoc]
    _ ≤ k*(∑ y ∈ J, k*(E y).card) := Nat.mul_le_mul_left _ (sum_le_sum fun y hy => (h y hy).1)
    _ ≤ _ := by
      rw [← mul_sum,← mul_assoc,← pow_two]
      exact Nat.mul_le_mul_left _ cnt

theorem dense_of_pivot (h : PivotBound) : DenseDegree := by
  intro C
  obtain ⟨m,k,n₀,hm,get⟩ := h C
  refine ⟨m,k^2,n₀,hm,?_⟩
  intro P hn hp hd
  obtain ⟨x,hx,s,hs,J,sub,big,rich⟩ := get P hn hp hd
  exact ⟨s,hs,pivot_count hp hx hs sub big rich⟩

theorem planar_of_pivot (pack : Core.Packing) (charts : Derivative.RegularCharts)
    (arith : Reduction.SquareUniformity) (many : Reduction.ManyShapes) (h : PivotBound) :
    Reduction.PlanarDivergence := planar_of_dense pack charts arith many (dense_of_pivot h)

#print axioms planar_of_pivot
end Erdos657.Velocity.Flux
