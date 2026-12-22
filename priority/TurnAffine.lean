import RichPlane
import Erdos657.ChartsExtension
import Erdos657.Packing

/-!
# The two affine coefficients of a motion in a split image

In the original plane conjugation inverts a unit multiplier.
Transport the two difference identities to the image field first,
then normalize the two coefficients by a common real factor.
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open scoped Classical ComplexConjugate

variable {K : Subfield ℝ}

theorem spin_swap_fst (p : Quad K) :
    (spin (p.1,p.2.swap)).1 = -(spin p).1 := by
  change complexCode (p.2.2 - p.2.1) / complexCode (p.1.2 - p.1.1) =
    -(complexCode (p.2.1 - p.2.2) / complexCode (p.1.2 - p.1.1))
  rw [complexCode_sub, complexCode_sub p.2.1 p.2.2, ← neg_div, neg_sub]

theorem turn_mirror {g : Turn K} (hg : ‖(g.1 : ℂ)‖ = 1)
    {x y z w : Plane K} (hx : Hit g x z) (hy : Hit g y w) :
    g.1 * complexCode (mirror (z - w)) = complexCode (mirror (x - y)) := by
  have h := congrArg Subtype.val (hy.diff hx)
  change (complexCode (z-w) : ℂ) = (g.1 : ℂ) * (complexCode (x-y) : ℂ) at h
  have e (v : Plane K) : (complexCode (mirror v) : ℂ) = conj (complexCode v : ℂ) := rfl
  apply Subtype.ext
  rw [Subfield.coe_mul, e, e, h, map_mul, ← mul_assoc, Complex.mul_conj,
    ← Complex.sq_norm, hg]
  simp

variable {ι : Type} {Q : ι → Core.Point} {U : Finset ι} {R : ℝ} {Y : ι → Derivative.Vec}

theorem turn_affine (hY : Admits Q U R Y) :
    ∃ a b : Turn (Core.realField Q) → ℂ,
      (∀ g, ‖a g‖ + ‖b g‖ = 1) ∧
      (∀ p : Quad (Core.realField Q),
        a (spin (p.1,p.2.swap)) = -(a (spin p)) ∧
        b (spin (p.1,p.2.swap)) = b (spin p)) ∧
      ∀ g, ‖(g.1 : ℂ)‖ = 1 → ∀ x y z w : ι,
        Hit g (Core.sites Q x) (Core.sites Q z) → Hit g (Core.sites Q y) (Core.sites Q w) →
        b g * ((Y z).1 - (Y w).1) = a g * ((Y x).1 - (Y y).1) ∧
        a g * ((Y z).2 - (Y w).2) = b g * ((Y x).2 - (Y y).2) := by
  obtain ⟨_, f, s, t, rfl⟩ := hY
  obtain ⟨σ, h₁, h₂⟩ := Charts.image_extension Q f
  let k (g : Turn (Core.realField Q)) := (‖σ g.1‖ + 1)⁻¹
  refine ⟨fun g => σ g.1 * (k g : ℂ), fun g => (k g : ℂ), ?_, ?_, ?_⟩
  · intro g
    dsimp only
    have h : 0 < k g := by unfold k; positivity
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h, ← add_one_mul]
    exact mul_inv_cancel₀ (by positivity)
  · intro p
    simp only [k, spin_swap_fst, map_neg, norm_neg, neg_mul, and_self]
  intro g hg x y z w hx hy
  have hd := congrArg σ (hy.diff hx)
  have hm := congrArg σ (turn_mirror hg hx hy)
  simp only [complexCode_sub, map_mul, map_sub, h₁] at hd
  simp only [mirror_sub, complexCode_sub, map_mul, map_sub, h₂] at hm
  simp only [Core.row, Function.comp_apply, Rigidity.normalize, add_sub_add_right_eq_sub,
    ← mul_sub]
  constructor
  · rw [hd]
    ring
  · linear_combination (k g : ℂ) * s.2 * hm

end Erdos657.Geometry
