import GeoTreeAngles

/-!
# One source ball sees most of a weighted family of displacements

The excluded family is chosen once for the entire ball of sources.
The weights can spread the cost over many different cuts.
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset Erdos657.Lower Erdos657.Geometry.IslandForce
open scoped Classical

variable {K : Subfield ℝ} {O V : Finset (Plane K)}
  {X Y : Plane K → ℂ} {u v : ℂ} {δ R : ℝ} {tol : Plane K → ℝ}

theorem Transverse.detect {ι : Type} (t : Transverse O V X Y u v δ R tol)
    (hne : O.Nonempty) (I : Finset ι) (l r : ι → Plane K) (μ : ι → ℝ)
    (nn : ∀ i ∈ I, 0 ≤ μ i) (pairs : ∀ i ∈ I, l i ∈ V ∧ r i ∈ V ∧
      0 < IslandForce.span X Y (l i) (r i)) :
    ∃ o ∈ O, ∃ B ⊆ I, O.card * (∑ i ∈ B, μ i) ≤ (∑ i ∈ I, μ i) ∧
      ∀ i ∈ I, i ∉ B → ∀ x : Plane K,
        (tol o - IslandForce.span X Y o x) * IslandForce.span X Y (l i) (r i) <
          ‖signal X Y x (l i) (r i)‖ := by
  let bad (o : Plane K) (i : ι) := ‖signal X Y o (l i) (r i)‖ ≤
    tol o * IslandForce.span X Y (l i) (r i)
  let B (o : Plane K) := I.filter (bad o)
  let cost (o : Plane K) := ∑ i ∈ B o, μ i
  have single (i : ι) (hi : i ∈ I) : (O.filter fun o => bad o i).card ≤ 1 := by
    obtain ⟨hy,hw,nz⟩ := pairs i hi
    refine card_le_one.mpr ?_
    intro a ha b hb
    exact t.single hy hw nz (mem_filter.mp ha).1 (mem_filter.mp hb).1
      (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have sumcost : ∑ o ∈ O, cost o ≤ ∑ i ∈ I, μ i := by
    simp only [cost,B,sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_of_le_one_left (nn i hi) (by exact_mod_cast single i hi)
  obtain ⟨o,ho,lo⟩ := exists_min_image O cost hne
  refine ⟨o,ho,B o,filter_subset _ _,?_,?_⟩
  · have e := (sum_le_sum lo).trans sumcost
    rw [sum_const,nsmul_eq_mul] at e
    exact e
  intro i hi good x
  have low := lt_of_not_ge (show ¬bad o i from fun e => good (mem_filter.mpr ⟨hi,e⟩))
  have obs := signal_change X Y x o (l i) (r i)
  rw [norm_sub_rev] at obs
  have ub := (norm_sub_le (signal X Y o (l i) (r i) - signal X Y x (l i) (r i))
    (-signal X Y x (l i) (r i)))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at ub
  linarith only [low,obs,ub]

#print axioms Transverse.detect
end Erdos657.Geometry.Tree
