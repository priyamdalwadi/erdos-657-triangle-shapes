import IsleShift
import GridMotion
import TubeChart
import CodeCross

/-!
# Cross motions have small relative displacement error

On every internal pair matched by a cross motion, the displacement
error is proportional to that pair's own size. This estimate is
unchanged by further rescaling either split coordinate.
-/

noncomputable section
namespace Erdos657.Geometry.Tube
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open Erdos657.Geometry.Residues Erdos657.Geometry.Grid Erdos657.Derivative
open scoped Classical

variable {K : Subfield ℝ} {U V : Finset (Plane K)} {X Y : Plane K → ℂ}
  {a b d : ℝ} {o e : Plane K}

def sourceGap (X : Plane K → ℂ) (p : Quad K) := X p.1.2-X p.1.1

def targetGap (X : Plane K → ℂ) (p : Quad K) := X p.2.1-X p.2.2

def Sliding (X : Plane K → ℂ) (p : Quad K) (d h : ℝ) :=
  d*‖targetGap X p - sourceGap X p‖ ≤ h*‖sourceGap X p‖

def Tracks (X : Plane K → ℂ) : Prop :=
  ∀ p q : Quad K, spin p = spin q → p.1.1 ≠ p.1.2 → q.1.1 ≠ q.1.2 →
    sourceGap X p * targetGap X q = targetGap X p * sourceGap X q

theorem tracks (σ : complexField K →+* ℂ) (s t : Vec) :
    Tracks (horizontal σ s t) ∧ Tracks (vertical σ s t) := by
  have h (p q : Quad K) (e : spin p = spin q) (hp : p.1.1 ≠ p.1.2) (hq : q.1.1 ≠ q.1.2) :
      complexCode (p.1.2-p.1.1)*complexCode (q.2.1-q.2.2) =
      complexCode (p.2.1-p.2.2)*complexCode (q.1.2-q.1.1) := by
    obtain ⟨i,j⟩ := spin_hits p hp
    obtain ⟨k,l⟩ := spin_hits q hq
    rw [i.diff j,k.diff l,e]
    ring
  constructor
  · intro p q e hp hq
    have eq := congrArg σ (h p q e hp hq)
    simp only [complexCode_sub,map_mul,map_sub] at eq
    unfold sourceGap targetGap horizontal
    linear_combination s.1^2*eq
  intro p q e hp hq
  have eq := congrArg σ (code_conjugate (h p q e hp hq))
  simp only [mirror_sub,complexCode_sub,map_mul,map_sub] at eq
  unfold sourceGap targetGap vertical
  linear_combination s.2^2*eq

theorem sliding (dis : Disjoint U V) (h : Tracks X)
    (du : ∀ x ∈ U, ‖X x-X o‖ ≤ a) (dv : ∀ x ∈ V, ‖X x-X e‖ ≤ b)
    (sep : d+a+b ≤ ‖X e-X o‖) {q : Quad K}
    (hq : q ∈ Grid.comparisons U spin ((twinPairs U V).image spin)) :
    Sliding X q d (2*(a+b)) := by
  obtain ⟨_,ne,inc⟩ := mem_filter.mp hq
  obtain ⟨p,hp,eq⟩ := mem_image.mp inc
  obtain ⟨hx,hy,hz,hw,_⟩ := twinPairs_mem hp
  have cap (x) (hx : x ∈ U) (y) (hy : y ∈ V) :
      ‖(X y-X x)-(X e-X o)‖ ≤ a+b := by
    rw [show (X y-X x)-(X e-X o) = (X y-X e)-(X x-X o) by ring, add_comm]
    exact (norm_sub_le _ _).trans (add_le_add (dv y hy) (du x hx))
  have l : ‖sourceGap X p-(X e-X o)‖ ≤ a+b := cap _ hx _ hy
  have w : ‖targetGap X p-(X e-X o)‖ ≤ a+b := cap _ hz _ hw
  have low : d ≤ ‖sourceGap X p‖ := by
    have v := norm_sub_le (sourceGap X p) (sourceGap X p-(X e-X o))
    rw [sub_sub_cancel] at v
    linarith only [v,sep,l]
  have up : ‖targetGap X p-sourceGap X p‖ ≤ 2*(a+b) := by
    rw [← sub_sub_sub_cancel_right (targetGap X p) (sourceGap X p) (X e-X o),two_mul]
    exact (norm_sub_le _ _).trans (add_le_add w l)
  have law := h p q eq (fun e => disjoint_left.mp dis (e ▸ hx) hy) ne
  unfold Sliding
  refine (mul_le_mul_of_nonneg_right low (norm_nonneg _)).trans ?_
  rw [← norm_mul,mul_sub,law,← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right up (norm_nonneg _)

#print axioms sliding
#print axioms tracks
end Erdos657.Geometry.Tube
