import TurnSums
import TurnCenter
import TurnCross
import TurnAffine

/-!
# One comparison in both target orders
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {K : Subfield ℝ} {ι : Type} {U : Finset ι} {X : ι → Plane K}
  {I : Finset (ι → Vec)} {E : Finset (PairSite K)} {H : ℕ} {B : Plane K → ι}
  {a b : (ι → Vec) → Turn K → ℂ} {p : Quad K}

def errs (I : Finset (ι → Vec)) (a b : (ι → Vec) → Turn K → ℂ)
    (A : Turn K → ι → ι) (i : ι → Vec) (g : Turn K) (x : ι) :=
  defect I first a b A i g x + defect I second b a A i g x

def coords (I : Finset (ι → Vec)) (i : ι → Vec) (x : ι) : Vec :=
  (noise I first i x,noise I second i x)

private theorem eight (a b c d e f g h : ℂ) :
    let s := (‖a‖ + ‖b‖ + (‖c‖ + ‖d‖)) + (‖e‖ + ‖f‖ + (‖g‖ + ‖h‖))
    ‖a‖ ≤ s ∧ ‖b‖ ≤ s ∧ ‖c‖ ≤ s ∧ ‖d‖ ≤ s ∧ ‖g‖ ≤ s ∧ ‖h‖ ≤ s := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [norm_nonneg a,norm_nonneg b,norm_nonneg c,norm_nonneg d,
      norm_nonneg e,norm_nonneg f,norm_nonneg g,norm_nonneg h]

private theorem signed_from_eight {a b : ℂ} {x y z w : Vec} {p q : ℂ}
    (h : ‖a‖ + ‖b‖ = 1) :
    Signed a b x y z w
      ((‖b*z.1-a*x.1‖ + ‖a*z.2-b*x.2‖ + (‖b*w.1-a*y.1‖ + ‖a*w.2-b*y.2‖)) +
       (‖p‖ + ‖q‖ + (‖b*z.1+a*y.1‖ + ‖a*z.2+b*y.2‖))) := by
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆⟩ := eight (b*z.1-a*x.1) (a*z.2-b*x.2)
    (b*w.1-a*y.1) (a*w.2-b*y.2) p q (b*z.1+a*y.1) (a*z.2+b*y.2)
  exact ⟨h,a₁,a₂,a₃,a₄,a₅,a₆⟩

theorem both_signed (sub : E ⊆ U.image X ×ˢ U.image X)
    (ne : ∀ e ∈ E, e.1 ≠ e.2) (symm : ∀ e ∈ E, e.swap ∈ E)
    (inv : Function.LeftInverse B X) (hp : p ∈ couples E) (i : ι → Vec)
    (hn : ‖a i (spin p)‖ + ‖b i (spin p)‖ = 1)
    (hs : a i (spin (rev p)) = -(a i (spin p)) ∧ b i (spin (rev p)) = b i (spin p)) :
    Signed (a i (spin p)) (b i (spin p))
      (coords I i (B p.1.1)) (coords I i (B p.1.2))
      (coords I i (B p.2.2)) (coords I i (B p.2.1))
      (tally B (errs I a b (dest U X) i) p + tally B (errs I a b (dest U X) i) (rev p)) := by
  obtain ⟨_,_,ex,ey,_⟩ := roots sub ne inv hp
  obtain ⟨_,_,ex',ey',_⟩ := roots sub ne inv (couples_rev symm hp)
  unfold tally errs defect
  rw [ex,ey,ex',ey',hs.1,hs.2]
  simp only [rev,Prod.fst_swap,Prod.snd_swap,neg_mul,sub_neg_eq_add]
  let r := noise I second i
  let A := a i (spin p)
  let C := b i (spin p)
  have e (z y : ι) : ‖-(A * r z) - C * r y‖ = ‖A * r z + C * r y‖ := by
    rw [show -(A * r z) - C * r y = -(A * r z + C * r y) by ring,norm_neg]
  simp only [show ∀ z y : ι, ‖-(a i (spin p) * noise I second i z) -
      b i (spin p) * noise I second i y‖ = ‖a i (spin p) * noise I second i z +
        b i (spin p) * noise I second i y‖ from e]
  apply signed_from_eight hn


def errSum (I : Finset (ι → Vec)) (a b : (ι → Vec) → Turn K → ℂ)
    (A : Turn K → ι → ι) (g : Turn K) (x : ι) := ∑ i ∈ I, errs I a b A i g x

theorem point_estimate (sub : E ⊆ U.image X ×ˢ U.image X)
    (ne : ∀ e ∈ E, e.1 ≠ e.2) (symm : ∀ e ∈ E, e.swap ∈ E)
    (inv : Function.LeftInverse B X) (hp : p ∈ couples E)
    (hn : ∀ i ∈ I, ∀ g, ‖a i g‖ + ‖b i g‖ = 1)
    (hs : ∀ i ∈ I, ∀ q, a i (spin (rev q)) = -(a i (spin q)) ∧ b i (spin (rev q)) = b i (spin q))
    {M : ℝ} (bd : ∀ i ∈ I, ∀ x ∈ U, Bounded M (coords I i x)) :
    tensorSq I (noise I first) (noise I second) (B p.1.1) (B p.1.2) ≤
      diagonalTerm I (noise I first) (noise I second) (B p.1.1) (B p.1.2) +
      32*M^3 * (tally B (errSum I a b (dest U X)) p +
        tally B (errSum I a b (dest U X)) (rev p)) := by
  obtain ⟨h,h'⟩ := mem_product.mp (mem_filter.mp hp).1
  obtain ⟨hx,_⟩ := slot inv (mem_product.mp (sub h)).1
  obtain ⟨hy,_⟩ := slot inv (mem_product.mp (sub h)).2
  obtain ⟨hw,_⟩ := slot inv (mem_product.mp (sub h')).1
  obtain ⟨hz,_⟩ := slot inv (mem_product.mp (sub h')).2
  have h := sum_le_sum (s := I) fun i hi =>
    (both_signed sub ne symm inv hp i (hn i hi _) (hs i hi p)).square
      (bd i hi _ hx) (bd i hi _ hy) (bd i hi _ hz) (bd i hi _ hw)
  simp only [kernel,norm_neg,sum_add_distrib,← Complex.re_sum,← mul_sum,tally] at h
  unfold tensorSq diagonalTerm tally errSum
  exact h.trans (add_le_add (Complex.re_le_norm _) le_rfl)

#print axioms point_estimate

end Erdos657.Geometry
