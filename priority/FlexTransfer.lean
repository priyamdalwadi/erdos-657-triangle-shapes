import FlexData

/-!
# Mismatched comparisons of admissible arrays

The label estimate uses the original population and its distances
directly. The comparison identity for an array is enough to cancel
the length product in the tensor decomposition.
-/
noncomputable section
namespace Erdos657.Geometry.Arrays
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {K : Subfield ℝ} {U : Finset (Plane K)} {I : Finset (Plane K → Vec)}
  {C : ℕ} {R δ : ℝ}

theorem array_cost (hu : U.Nonempty) (hp : Proper U) (hd : (distances U).card ≤ C*U.card)
    (hi : I.Nonempty) (hr : 1 ≤ R) (he : 0 < δ)
    (ha : ∀ X ∈ I, Admissible U R X) (hs : Selected U I δ)
    (ma : mass U I (noise I first) ≤ δ * I.card * (U.card : ℝ)^2)
    (mb : mass U I (noise I second) ≤ δ * I.card * (U.card : ℝ)^2) :
    (∑ x ∈ U, ∑ y ∈ U, edgeCost I (fun X => tensor (noise I first X) (noise I second X))
      (errorEdge I first second) x y) ≤ modelCost (2*C+1 : ℕ) R δ * I.card * (U.card : ℝ)^2 := by
  have hn : ∀ X ∈ I, Core.Normalized U R X := fun X hx => (ha X hx).1
  have u (X) (hx : X ∈ I) (x) (h : x ∈ U) : ‖noise I first X x‖ ≤ 2*R :=
    noise_norm (zero_le_one.trans hr) (fun Y hy => ((hn Y hy).2.2.2.2 x h).1) X hx
  have v (X) (hx : X ∈ I) (x) (h : x ∈ U) : ‖noise I second X x‖ ≤ 2*R :=
    noise_norm (zero_le_one.trans hr) (fun Y hy => ((hn Y hy).2.2.2.2 x h).2) X hx
  have hd' : ((allLabels U).card : ℝ) ≤ (↑(2*C+1 : ℕ) : ℝ)*U.card := by
    exact_mod_cast labels_size hu hd
  have hw : ∀ X ∈ I, ∃ w : K → ℂ, (∀ r ∈ allLabels U, ‖w r‖ ≤ 4*R^2) ∧
      ∀ x ∈ U, ∀ y ∈ U, prodGap (first X) (second X) x y = w (lengthLabel x y) :=
    fun X hx => gap_labels (ha X hx)
  exact edgeCost_total hi (approx_error hr (by positivity) he hs hn
    (fun _ hx _ hy => label_mem hx hy) (proper_label hp) hd' hw)
    (tensor_mean he.le u v ma mb)

theorem array_equal_gap {X : Plane K → Vec} (h : Admissible U R X)
    {x y z w : Plane K} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hw : w ∈ U)
    (eq : len (x,y) = len (w,z)) :
    prodGap (first X) (second X) x y = prodGap (first X) (second X) z w := by
  have hh : prodGap (first X) (second X) x y = prodGap (first X) (second X) w z :=
    h.2.1 x hx y hy w hw z hz eq
  rw [hh]
  unfold prodGap
  ring

theorem array_mismatch (hu : U.Nonempty) (hp : Proper U) (hd : (distances U).card ≤ C*U.card)
    (hi : I.Nonempty) (hr : 1 ≤ R) (he : 0 < δ)
    (ha : ∀ X ∈ I, Admissible U R X) (hs : Selected U I δ)
    (ma : mass U I (noise I first) ≤ δ * I.card * (U.card : ℝ)^2)
    (mb : mass U I (noise I second) ≤ δ * I.card * (U.card : ℝ)^2)
    {t c β : ℝ} (ht : 0 < t) (hc : 0 < c) (_hb : 0 < β)
    (cost : modelCost (2*C+1 : ℕ) R δ ≤ c*β/4)
    {E : Finset (PairSite K)} (sub : E ⊆ U ×ˢ U) :
    ((mismatches U id I (stretch t (noise I first))
      (stretch t⁻¹ (noise I second)) c E).card : ℝ) ≤ β * U.card^3 := by
  have h₁ := array_cost hu hp hd hi hr he ha hs ma mb
  let T := fun X => tensor (noise I first X) (noise I second X)
  let f := errorEdge I first second
  let W := edgeCost I T f
  obtain ⟨k,hk⟩ := tensor_decompose I (first (ι := Plane K)) second
  have h₂ : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ w ∈ U,
      len (x,y) = len (w,z) →
      discrepancy I (stretch t (noise I first)) (stretch t⁻¹ (noise I second)) x y z w ≤
        W x y + W z w := by
    intro x hx y hy z hz w hw eq
    simp only [discrepancy,stretch_tensor ht]
    refine edgeCost_controls hi T f x y z w (k x y - k z w) ?_
    intro X hX
    unfold T f
    rw [hk,hk,array_equal_gap (ha X hX) hx hy hz hw eq]
    ring
  have h₃ := mismatches_le (a := id) hp sub hc (fun x _ y _ => edgeCost_nonneg I T f x y) h₁ h₂
  have hm : 0 < (I.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hi)
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cost
    (Nat.cast_nonneg I.card)) (sq_nonneg (U.card : ℝ))
  apply le_of_mul_le_mul_left _ (mul_pos hc hm)
  exact h₃.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₄
    (by norm_num : (0:ℝ) ≤ 4)) (Nat.cast_nonneg _)).trans_eq (by ring))

#print axioms array_cost
#print axioms array_mismatch

end Erdos657.Geometry.Arrays
