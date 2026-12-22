import VFlowCommon
import VFlowLimit

/-!
# Uniform sparsity of edges of bounded individual degree

All squared lengths can be multiplied by an arbitrary common positive
scalar. No common field of definition for the selected lengths is assumed.
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Heron Polynomial
open scoped Classical

open Core

def cheap (s : ℝ) (m : ℕ) (x y : Point) := 0 < s*d x y ∧ SmallValue (s*d x y) m

def budgetCount (P : Finset Point) (s : ℝ) (m : ℕ) :=
  ∑ i ∈ P, (P.filter fun x => cheap s m i x).card

private theorem sub_control {P S : Finset Point} {C L : ℕ}
    (hp : Reduction.Proper P) (hd : (Shapes.distances P).card ≤ C*P.card)
    (sub : S ⊆ P) (size : P.card ≤ L*S.card) :
    Reduction.Proper S ∧ (Shapes.distances S).card ≤ (C*L)*S.card := by
  refine ⟨fun _ hx _ hy _ hz => hp _ (sub hx) _ (sub hy) _ (sub hz),?_⟩
  have h : Shapes.distances S ⊆ Shapes.distances P :=
    erase_subset_erase _ (image_mono _ (product_subset_product sub sub))
  exact (card_le_card h).trans (hd.trans ((Nat.mul_le_mul_left C size).trans_eq (mul_assoc _ _ _).symm))

theorem sparse_degrees (pack : Core.Packing) (charts : Derivative.RegularCharts)
    (arith : Reduction.SquareUniformity) (many : Reduction.ManyShapes)
    (C m k : ℕ) (hm : 0 < m) :
    ∃ n₀ : ℕ, ∀ P : Finset Point, n₀ ≤ P.card → Reduction.Proper P →
      (Shapes.distances P).card ≤ C*P.card →
      ∀ s : ℝ, 0 < s → k * budgetCount P s m < P.card^2 := by
  let L := 2*k^2
  obtain ⟨N,rule⟩ := controlled_size pack charts arith many (C*L) (edgeCost m)
    (by unfold edgeCost; positivity)
  refine ⟨L*(N + (32*(C*L)+2)) + L + 1,?_⟩
  intro P hn hp hd s hs
  by_contra! dense
  obtain ⟨o,ho,e,he,ne,hS⟩ := two_pins P (cheap s m) (k := k) (by change L < _; omega) dense
  let S := P.filter fun i => cheap s m i o ∧ cheap s m i e
  change P.card ≤ L*S.card at hS
  have size : N+(32*(C*L)+2) < S.card := by
    by_contra! bad
    have u := Nat.mul_le_mul_left L bad
    omega
  have sub : S ⊆ P := filter_subset _ _
  obtain ⟨p,q⟩ := sub_control hp hd sub hS
  have ia (a) (h : a ∈ P) : Set.InjOn (fun i => s*d i a) S := by
    intro i hi j hj eq
    have h₁ : d i a = d j a := mul_left_cancel₀ hs.ne' eq
    rw [d_symm i a,d_symm j a] at h₁
    exact pin_inj hp h (sub hi) (sub hj) h₁
  have a (i) (h : i ∈ S) := (mem_filter.mp h).2.1
  have b (i) (h : i ∈ S) := (mem_filter.mp h).2.2
  exact rule S (by omega) p q s hs (all_edges p q (by omega)
    (fun i hi => (a _ hi).1) (fun i hi => (b _ hi).1) (ia _ ho) (ia _ he)
    (fun i hi => (a _ hi).2) (fun i hi => (b _ hi).2) (mul_ne_zero hs.ne' (d_ne ne)))

def DenseDegree : Prop :=
  ∀ C : ℕ, ∃ m k n₀ : ℕ, 0 < m ∧
    ∀ P : Finset Point, n₀ ≤ P.card → Reduction.Proper P →
    (Shapes.distances P).card ≤ C*P.card →
    ∃ s : ℝ, 0 < s ∧ P.card^2 ≤ k * budgetCount P s m

theorem planar_of_dense (pack : Core.Packing) (charts : Derivative.RegularCharts)
    (arith : Reduction.SquareUniformity) (many : Reduction.ManyShapes) (h : DenseDegree) :
    Reduction.PlanarDivergence := by
  intro C
  obtain ⟨m,k,n₁,hm,dense⟩ := h C
  obtain ⟨n₂,sparse⟩ := sparse_degrees pack charts arith many C m k hm
  refine ⟨n₁+n₂,?_⟩
  intro P hn hp
  by_contra! hd
  obtain ⟨s,hs,b⟩ := dense P (by omega) hp hd
  exact (not_le_of_gt (sparse P (by omega) hp hd s hs)) b

#print axioms sparse_degrees
#print axioms planar_of_dense
end Erdos657.Velocity.Flux
