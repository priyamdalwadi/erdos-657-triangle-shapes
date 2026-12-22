import GeoTreeAngles
import GeoTreeChain

/-!
# A finite dichotomy of source directions

Either many mutually transverse anchors are available, or a fixed
fraction of the weighted population has all its chord projections
separated. The loss depends only on the desired number of anchors.
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset Erdos657.Lower Erdos657.Geometry.IslandForce
open scoped Classical

theorem vector_chain {ι : Type} (U : Finset ι) (hu : U.Nonempty)
    (d : ι → ι → ℝ) {m : ℕ} (hm : 0 < m)
    (nn : ∀ x ∈ U, ∀ y ∈ U, 0 ≤ d x y) (sym : ∀ x y, d x y = d y x)
    (tri : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, d x z ≤ d x y + d y z)
    (f : ι → ℂ) (μ : ι → ℝ) (pos : ∀ x ∈ U, 0 ≤ μ x) :
    (∃ T ⊆ U, m ≤ T.card ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → d x y < ‖f y-f x‖) ∨
    ∃ T ⊆ U, T.Nonempty ∧ (∑ z ∈ U, μ z) ≤ (m:ℝ)^2 * ∑ z ∈ T, μ z ∧
      ∀ x ∈ T, ∀ y ∈ T, ‖f y-f x‖ ≤ 2*d x y := by
  rcases chain_or_color U d hm nn sym tri (fun x => (f x).re) with ⟨T,s,sz,h⟩|⟨c,h⟩
  · left
    refine ⟨T,s,sz,fun x hx y hy ne => (h _ hx _ hy ne).trans_le ?_⟩
    simpa only [Complex.sub_re] using Complex.abs_re_le_norm (f y-f x)
  rcases chain_or_color U d hm nn sym tri (fun x => (f x).im) with ⟨T,s,sz,g⟩|⟨b,g⟩
  · left
    refine ⟨T,s,sz,fun x hx y hy ne => (g _ hx _ hy ne).trans_le ?_⟩
    simpa only [Complex.sub_im] using Complex.abs_im_le_norm (f y-f x)
  right
  let _ : DecidableEq (Fin m × Fin m) := fun a b => Classical.propDecidable (a=b)
  obtain ⟨x,hx,big⟩ := heavy_color hu (fun y => (c y,b y)) μ pos
  refine ⟨U.filter (fun y => (c y,b y) = (c x,b x)),filter_subset _ _,⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩,?_,?_⟩
  · simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,sq] using big
  intro a ha z hz
  obtain ⟨ha,e⟩ := mem_filter.mp ha
  obtain ⟨hz,r⟩ := mem_filter.mp hz
  have l := e.trans r.symm
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,two_mul]
  exact add_le_add (h _ ha _ hz (congrArg Prod.fst l)) (g _ ha _ hz (congrArg Prod.snd l))

variable {K : Subfield ℝ} {O V : Finset (Plane K)}
  {X Y : Plane K → ℂ} {u v : ℂ} {δ R b : ℝ} {tol : Plane K → ℝ}

theorem chord_span (X Y : Plane K → ℂ) (hu : b ≤ ‖u‖) (hv : b ≤ ‖v‖)
    (x y : Plane K) :
    b * IslandForce.span X Y x y ≤
      ‖IslandForce.proj X Y u v y - IslandForce.proj X Y u v x‖ + ‖wedge X Y u v x y‖ := by
  let z := IslandForce.proj X Y u v y - IslandForce.proj X Y u v x
  let w := wedge X Y u v x y
  have a := norm_add_le z w
  have d := norm_sub_le z w
  rw [show z+w = (2:ℂ)*v*(X y-X x) by unfold z w IslandForce.proj wedge; ring,
    norm_mul,norm_mul,Complex.norm_ofNat] at a
  rw [show z-w = (2:ℂ)*u*(Y y-Y x) by unfold z w IslandForce.proj wedge; ring,
    norm_mul,norm_mul,Complex.norm_ofNat] at d
  change b*(‖X y-X x‖+‖Y y-Y x‖) ≤ ‖z‖+‖w‖
  linarith only [a,d,mul_le_mul_of_nonneg_right hu (norm_nonneg (Y y-Y x)),
    mul_le_mul_of_nonneg_right hv (norm_nonneg (X y-X x))]

set_option maxHeartbeats 600000 in
theorem projection_alternative {m : ℕ} (ho : O.Nonempty) (hm : 0 < m)
    (μ : Plane K → ℝ) (pos : ∀ x ∈ O, 0 ≤ μ x)
    (nn : ∀ x ∈ O, 0 ≤ tol x)
    (chord : parallel O V X Y u v δ)
    (rad : 0 ≤ R) (width : 0 ≤ δ)
    (bound : ∀ o ∈ O, ∀ y ∈ V, ∀ w ∈ V, ‖X y-X o‖ + ‖Y w-Y o‖ ≤ R)
    (hu : b ≤ ‖u‖) (hv : b ≤ ‖v‖) :
    (∃ T ⊆ O, m ≤ T.card ∧ Transverse T V X Y u v δ R tol) ∨
    ∃ T ⊆ O, T.Nonempty ∧ (∑ z ∈ O, μ z) ≤ (m:ℝ)^2 * ∑ z ∈ T, μ z ∧
      ∀ x ∈ T, ∀ y ∈ T,
      (b-2*δ)*IslandForce.span X Y x y ≤
        ‖IslandForce.proj X Y u v y-IslandForce.proj X Y u v x‖ + 2*R*(tol x+tol y) := by
  let d (x y : Plane K) := R*(tol x+tol y) + δ*IslandForce.span X Y x y
  let f (x : Plane K) := v*X x-u*Y x
  have eq (x y : Plane K) : f y-f x = wedge X Y u v x y := by unfold f wedge; ring
  have nonneg (x) (hx : x ∈ O) (y) (hy : y ∈ O) : 0 ≤ d x y :=
    add_nonneg (mul_nonneg rad (add_nonneg (nn x hx) (nn y hy)))
      (mul_nonneg width (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have sym (x y : Plane K) : d x y = d y x := by
    unfold d IslandForce.span
    rw [norm_sub_rev (X y),norm_sub_rev (Y y),add_comm (tol x)]
  have tri (x) (_ : x ∈ O) (y) (hy : y ∈ O) (z) (_ : z ∈ O) :
      d x z ≤ d x y + d y z := by
    have tr (Z : Plane K → ℂ) : ‖Z z-Z x‖ ≤ ‖Z z-Z y‖+‖Z y-Z x‖ := by
      simpa using norm_add_le (Z z-Z y) (Z y-Z x)
    unfold d IslandForce.span
    linarith only [mul_nonneg rad (nn y hy),
      mul_le_mul_of_nonneg_left (add_le_add (tr X) (tr Y)) width]
  rcases vector_chain O ho d hm nonneg sym tri f μ pos with
    ⟨T,s,sz,h⟩|⟨T,s,ne,sz,h⟩
  · left
    refine ⟨T,s,sz,fun x hx => chord x (s hx),rad,fun x hx => bound x (s hx),?_⟩
    intro x hx y hy ne
    rw [← eq]
    exact h x hx y hy ne
  right
  refine ⟨T,s,ne,sz,?_⟩
  intro x hx y hy
  have l := h x hx y hy
  rw [eq] at l
  unfold d at l
  linarith only [l,chord_span X Y hu hv x y]

#print axioms projection_alternative
end Erdos657.Geometry.Tree
