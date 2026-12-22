import TensorError
import TensorBilinear
import TensorSelect

/-!
# The mean squared error in the length model goes to zero uniformly
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Packing Erdos657.Core Erdos657.Derivative
open scoped Classical

variable {ι Λ : Type} {U : Finset ι} {I : Finset (ι → Vec)}
  {D : Finset Λ} {d : ι → ι → Λ} {R L δ : ℝ}

def loss (L R e : ℝ) :=
  2 * (3 * (4*L*R^3*Real.sqrt e) + 2 * (8*R^3*Real.sqrt e))

theorem approx_error (hr : 1 ≤ R) (hl : 0 < L) (he : 0 < δ)
    (hs : Selected U I δ) (hn : ∀ X ∈ I, Normalized U R X)
    (hd : ∀ x ∈ U, ∀ y ∈ U, d x y ∈ D) (pin : ∀ x ∈ U, Set.InjOn (d x) U)
    (hc : (D.card : ℝ) ≤ L * U.card)
    (hw : ∀ X ∈ I, ∃ w : Λ → ℂ, (∀ r ∈ D, ‖w r‖ ≤ 4 * R ^ 2) ∧
      ∀ x ∈ U, ∀ y ∈ U, prodGap (first X) (second X) x y = w (d x y)) :
    errorCost U I first second ≤ loss L R (8*R^2*δ) * I.card * (U.card : ℝ)^2 := by
  have rp : 0 < R := by linarith
  let e := 8 * R^2 * δ
  have ep : 0 < e := by unfold e; positivity
  let τ := 4*L*R^3*Real.sqrt e
  have ht : 0 < τ := by unfold τ; positivity
  have eh : 16*L^2*R^6*e ≤ τ^2 := by
    unfold τ
    rw [mul_pow,Real.sq_sqrt ep.le]
    exact le_of_eq (by ring)
  have aa (X) (hX : X ∈ I) (x) (hx : x ∈ U) : ‖first X x‖ ≤ R :=
    ((hn X hX).2.2.2.2 x hx).1
  have bb (X) (hX : X ∈ I) (x) (hx : x ∈ U) : ‖second X x‖ ≤ R :=
    ((hn X hX).2.2.2.2 x hx).2
  let f := fun (X : ι → Vec) x => first X x * second X x
  have ff (X) (hX : X ∈ I) (x) (hx : x ∈ U) : ‖f X x‖ ≤ R^2 := by
    unfold f
    rw [norm_mul,sq]
    exact mul_le_mul (aa X hX x hx) (bb X hX x hx) (norm_nonneg _) rp.le
  have af : mass U I (noise I f) ≤ e * I.card * (U.card : ℝ)^2 := by
    have h (X) (hX : X ∈ I) (x) (hx : x ∈ U) : ‖noise I f X x‖ ≤ 2*R^2 :=
      noise_norm (by positivity) (fun Y hY => ff Y hY x hx) X hX
    refine (hs.prod.gram_mass (by positivity) h).trans_eq ?_
    unfold e
    ring
  have weak : 8*R*δ*I.card*(U.card : ℝ)^2 ≤ e*I.card*(U.card : ℝ)^2 := by
    have h : 8*R*δ ≤ e := by
      unfold e
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by nlinarith : R ≤ R^2) (by norm_num)) he.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
      (Nat.cast_nonneg _)) (sq_nonneg _)
  have ma := (hs.mass_fst rp.le hn).trans weak
  have mb := (hs.mass_snd rp.le hn).trans weak
  have ag (x) (hx : x ∈ U) : ‖center I first x‖ ≤ R :=
    center_norm rp.le (fun X hX => aa X hX x hx)
  have bg (x) (hx : x ∈ U) : ‖center I second x‖ ≤ R :=
    center_norm rp.le (fun X hX => bb X hX x hx)
  have u (X) (hX : X ∈ I) (x) (hx : x ∈ U) : ‖noise I first X x‖ ≤ 2*R :=
    noise_norm rp.le (fun Y hY => aa Y hY x hx) X hX
  have v (X) (hX : X ∈ I) (x) (hx : x ∈ U) : ‖noise I second X x‖ ≤ 2*R :=
    noise_norm rp.le (fun Y hY => bb Y hY x hx) X hX
  have h₁ := label_test hd pin hc rp ht ep eh
    (g := fun _ => (1:ℂ)) (fun x _ => by simpa using hr) af hw
  have h₂ := label_test hd pin hc rp ht ep eh bg ma hw
  have h₃ := label_test hd pin hc rp ht ep eh ag mb hw
  have h₄ := bil_tensor_zero
    (noise_centered (a := first) (fun X hX => (hn X hX).1))
    (noise_centered (a := second) (fun X hX => (hn X hX).2.1)) (noise I f)
  have h₅ := bil_tensor_bound rp.le ep.le u v ma mb u bg
  have h₆ := bil_tensor_bound rp.le ep.le u v ma mb v ag
  refine (error_cost U I first second).trans (le_trans
    (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄.le) h₅) h₆)
      (by norm_num : (0:ℝ) ≤ 2)) ?_)
  unfold τ e loss
  exact le_of_eq (by ring)

end Erdos657.Geometry
