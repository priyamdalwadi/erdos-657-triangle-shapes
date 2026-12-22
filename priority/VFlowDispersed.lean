import VFlowRelative

/-!
# Arbitrarily many embeddings almost disjoint on all quotients of lengths
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Heron Polynomial
open scoped Classical

open Core Rigidity Sampling

variable {P G : Finset Point}

def ratioAgreements (o e : G) (f g : Image (array o e)) :=
  agrees (G.attach.offDiag ×ˢ G.attach.offDiag) (relative o e) f g

theorem separated_quotients {o e : G} (he : e ≠ o) (sub : G ⊆ P)
    {k m t : ℕ} (hn : 0 < P.card) (hm : 0 < m) (size : (2*k)*(2*t) ≤ m)
    (h : ∀ s : ℝ, 0 < s → (2*k) * budgetCount P s m < P.card^2) :
    ∃ w : Fin t → Image (array o e), ∀ i j, i ≠ j →
      k * (ratioAgreements o e (w i) (w j)).card < (P.card^2)^2 := by
  let U := G.attach.offDiag ×ˢ G.attach.offDiag
  let S := U.filter (fun u => ∀ f : Image (array o e), Moves (f (relative o e u)) m)
  have exc := exceptional_bound he sub hn h
  have cap : S.card ≤ (P.card^2)^2 := by
    apply (card_le_card (show S ⊆ U from filter_subset _ _)).trans
    unfold U
    rw [card_product,pow_two (P.card^2)]
    exact Nat.mul_le_mul (off_bound sub) (off_bound sub)
  obtain ⟨w,b⟩ := separated (SplitField (array o e)).val S (relative o e) hm size
    (fun _ hu => (mem_filter.mp hu).2)
  refine ⟨w,?_⟩
  intro i j ne
  have rest := (b i j ne).trans cap
  have subset : ratioAgreements o e (w i) (w j) ⊆
      exceptional o e m ∪ agrees S (relative o e) (w i) (w j) := by
    intro u hu
    obtain ⟨a,d⟩ := mem_filter.mp hu
    by_cases c : ∀ f : Image (array o e), Moves (f (relative o e u)) m
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨a,c⟩,d⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨a,c⟩)
  have q := Nat.mul_le_mul_left (2*k) ((card_le_card subset).trans (card_union_le _ _))
  rw [mul_add] at q
  simp only [mul_assoc 2 k] at exc rest q
  omega

theorem dispersed (pack : Core.Packing) (charts : Derivative.RegularCharts)
    (arith : Reduction.SquareUniformity) (many : Reduction.ManyShapes) (C k t : ℕ) :
    ∃ n₀ : ℕ, ∀ P : Finset Point, n₀ ≤ P.card → Reduction.Proper P →
      (Shapes.distances P).card ≤ C*P.card →
      ∀ G ⊆ P, ∀ o e : G, e ≠ o →
      ∃ w : Fin t → Image (array o e), ∀ i j, i ≠ j →
      k * (ratioAgreements o e (w i) (w j)).card < (P.card^2)^2 := by
  let m := (2*k)*(2*t)+1
  have hm : 0 < m := Nat.succ_pos _
  obtain ⟨N,sparse⟩ := sparse_degrees pack charts arith many C m (2*k) hm
  refine ⟨N+1,?_⟩
  intro P hn hp hd G sub o e he
  exact separated_quotients he sub (by omega) hm (Nat.le_succ _) (sparse P (by omega) hp hd)

#print axioms dispersed
end Erdos657.Velocity.Flux
