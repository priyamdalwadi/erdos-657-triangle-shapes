import GeoTreeAlternative
import GeoTreeDetect

/-!
# Visible source subfamilies or a source ball detecting most target gaps

Weights on the two populations and on the target gaps are independent.
The angular alternative can be used before fixing the target tests.
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset Erdos657.Lower Erdos657.Geometry.IslandForce
open scoped Classical

variable {K : Subfield ℝ} {O V : Finset (Plane K)} {m : ℕ}
  {X Y : Plane K → ℂ} {u v : ℂ} {δ R b : ℝ} {tol : Plane K → ℝ}

theorem projection_choice (ho : O.Nonempty) (hm : 0 < m)
    (μ : Plane K → ℝ) (pos : ∀ x ∈ O, 0 ≤ μ x)
    (nn : ∀ x ∈ O, 0 ≤ tol x)
    (chord : parallel O V X Y u v δ)
    (rad : 0 ≤ R) (width : 0 ≤ δ)
    (bound : ∀ o ∈ O, ∀ y ∈ V, ∀ w ∈ V, ‖X y-X o‖ + ‖Y w-Y o‖ ≤ R)
    (hu : b ≤ ‖u‖) (hv : b ≤ ‖v‖) (thin : 8*δ ≤ b)
    (separate : ∀ x ∈ O, ∀ y ∈ O, x ≠ y →
      8*R*(tol x+tol y) ≤ b*IslandForce.span X Y x y) :
    (∃ T ⊆ O, T.Nonempty ∧ (∑ z ∈ O, μ z) ≤ (m:ℝ)^2 * ∑ z ∈ T, μ z ∧
      ∀ x ∈ T, ∀ y ∈ T, b/2*IslandForce.span X Y x y ≤
      ‖IslandForce.proj X Y u v y-IslandForce.proj X Y u v x‖) ∨
    (∀ {ι : Type} (I : Finset ι) (l r : ι → Plane K) (ν : ι → ℝ),
      (∀ i ∈ I, 0 ≤ ν i) →
      (∀ i ∈ I, l i ∈ V ∧ r i ∈ V ∧ 0 < IslandForce.span X Y (l i) (r i)) →
      ∃ o ∈ O, ∃ B ⊆ I, (m:ℝ) * (∑ i ∈ B, ν i) ≤ (∑ i ∈ I, ν i) ∧
        ∀ i ∈ I, i ∉ B → ∀ x : Plane K, IslandForce.span X Y o x ≤ tol o / 2 →
          tol o/2 * IslandForce.span X Y (l i) (r i) < ‖signal X Y x (l i) (r i)‖) := by
  rcases projection_alternative ho hm μ pos nn chord rad width bound hu hv with
    ⟨T,s,sz,t⟩|⟨T,s,hT,sz,h⟩
  · right
    intro ι I l r ν nonneg pairs
    obtain ⟨o,ho',B,sub,small,pass⟩ :=
      t.detect (card_pos.mp (hm.trans_le sz)) I l r ν nonneg pairs
    refine ⟨o,s ho',B,sub,?_,?_⟩
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sz)
        (sum_nonneg fun i hi => nonneg _ (sub hi))).trans small
    intro i hi ok x within
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (show tol o/2 ≤ tol o - IslandForce.span X Y o x by linarith only [within])
      (pairs i hi).2.2.le) (pass i hi ok x)
  left
  refine ⟨T,s,hT,sz,?_⟩
  intro x hx y hy
  by_cases e : x = y
  · simp [e,IslandForce.span]
  have sn : 0 ≤ IslandForce.span X Y x y := add_nonneg (norm_nonneg _) (norm_nonneg _)
  linarith only [h x hx y hy,mul_le_mul_of_nonneg_right thin sn,separate x (s hx) y (s hy) e]

#print axioms projection_choice
end Erdos657.Geometry.Tree
