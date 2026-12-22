import FlexData

/-!
# Tail energy with a motion law on the finite population
-/

noncomputable section
namespace Erdos657.Geometry.Arrays
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {K : Subfield ℝ} {U : Finset (Plane K)} {I : Finset (Plane K → Vec)}
  {E : Finset (PairSite K)} {C N : ℕ} {R ε ρ : ℝ}

set_option maxHeartbeats 900000 in
theorem array_energy (hR : 1 ≤ R) (he : 0 ≤ ε)
    (ha : ∀ i ∈ I, Admissible U R i)
    (ma : mass U I (noise I first) ≤ ε * I.card * (U.card : ℝ)^2)
    (mb : mass U I (noise I second) ≤ ε * I.card * (U.card : ℝ)^2)
    {B : Plane K → Plane K}
    (sub : E ⊆ U.image (id : Plane K → Plane K) ×ˢ U.image (id : Plane K → Plane K))
    (pr : Proper (U.image (id : Plane K → Plane K))) (inv : Function.LeftInverse B (id : Plane K → Plane K))
    (ne : ∀ e ∈ E, e.1 ≠ e.2) (symm : ∀ e ∈ E, e.swap ∈ E)
    (hN : 1 ≤ (N : ℝ)) (hr : 0 ≤ ρ)
    (hr' : 2*R^2*((2*R)^2/N+ε) ≤ ρ^2) :
    (∑ p ∈ twice E ((N+1)^2), tensorSq I (noise I first) (noise I second)
      (B p.1.1) (B p.1.2)) ≤ tailLoss R ε ρ * I.card * (U.card : ℝ)^3 := by
  let X : Plane K → Plane K := id
  let H := (N+1)^2
  let F := family E H
  let D := domain U X
  let A := dest U X
  have m := family_motions sub ne inv.injective H
  have pin : ∀ x ∈ U, Set.InjOn (fun y => len (X x,X y)) U := by
    intro x hx y hy z hz h
    exact inv.injective (proper_label pr _ (mem_image_of_mem X hx)
      (mem_image_of_mem X hy) (mem_image_of_mem X hz) h)
  have big (g) (hg : g ∈ F) : (N : ℝ) + 1 ≤ (D g).card := family_size sub ne hg
  choose! a b ab swap diff using fun i hi => (ha i hi).2.2
  have ap (i) (hi : i ∈ I) (g) (_ : g ∈ F) : ‖a i g‖ ≤ 1 :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans_eq (ab i hi g)
  have bp (i) (hi : i ∈ I) (g) (_ : g ∈ F) : ‖b i g‖ ≤ 1 :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans_eq (ab i hi g)
  have ua (i) (hi : i ∈ I) (x) (hx : x ∈ U) : ‖first i x‖ ≤ R :=
    ((ha i hi).1.2.2.2.2 x hx).1
  have ub (i) (hi : i ∈ I) (x) (hx : x ∈ U) : ‖second i x‖ ≤ R :=
    ((ha i hi).1.2.2.2.2 x hx).2
  have da := defect_total m pin hN big hR ua ma ap bp
    (fun i hi g hg _ hx _ hy => (diff i hi g (family_unit sub ne hg)
      _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 _ (dest_mem hx) _ (dest_mem hy)
      (hit_dest hx) (hit_dest hy)).1) hr hr'
  have db := defect_total m pin hN big hR ub mb bp ap
    (fun i hi g hg _ hx _ hy => (diff i hi g (family_unit sub ne hg)
      _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 _ (dest_mem hx) _ (dest_mem hy)
      (hit_dest hx) (hit_dest hy)).2) hr hr'
  let f := errSum I a b A
  have total : (∑ g ∈ F, (D g).card * ∑ x ∈ D g, f g x) ≤
      2 * (Real.sqrt (48*R^2*ρ) * I.card * (U.card : ℝ)^3) := by
    simp only [f,errSum,errs,sum_add_distrib,mul_add]
    rw [two_mul]
    exact add_le_add da db
  have nn : ∀ g x, 0 ≤ f g x := by
    intro g x
    unfold f errSum errs defect
    positivity
  have cost := (twice_sum sub ne symm inv H nn).trans
    (mul_le_mul_of_nonneg_left total (by norm_num : (0:ℝ) ≤ 4))
  have rp : 0 ≤ R := zero_le_one.trans hR
  have u (i) (hi : i ∈ I) (x) (hx : x ∈ U) : ‖noise I first i x‖ ≤ 2*R :=
    noise_norm rp (fun j hj => ua j hj x hx) _ hi
  have v (i) (hi : i ∈ I) (x) (hx : x ∈ U) : ‖noise I second i x‖ ≤ 2*R :=
    noise_norm rp (fun j hj => ub j hj x hx) _ hi
  have diag := (source_sum sub pr inv H (f := diagonalTerm I (noise I first) (noise I second))
    (fun _ _ => norm_nonneg _)).trans (mul_le_mul_of_nonneg_left
      (diagonal_bound (by positivity) he u v ma mb) (Nat.cast_nonneg _))
  have bd (i) (hi : i ∈ I) (x) (hx : x ∈ U) : Bounded (2*R) (coords I i x) :=
    ⟨u i hi x hx, v i hi x hx⟩
  have e := sum_le_sum (s := twice E H) fun p hp =>
    point_estimate (a := a) (b := b) sub ne symm inv (mem_filter.mp hp).1 ab swap bd
  rw [sum_add_distrib,← mul_sum] at e
  exact e.trans ((add_le_add diag (mul_le_mul_of_nonneg_left cost
    (by positivity : 0 ≤ 32*(2*R)^3))).trans_eq (by unfold tailLoss; ring))

#print axioms array_energy
end Erdos657.Geometry.Arrays
