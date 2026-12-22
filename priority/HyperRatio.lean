import AlphaData

/-!
# Direct motions on one nonzero product level

Two source and target pairs of equal length have either equal or
reciprocal first-coordinate ratios. In the latter case, a direct
motion can match a third distinct residue only if the initial
source coordinates have equal squares. We use the two parallelism
laws as secant identities, without choosing affine translations.
-/

noncomputable section
namespace Erdos657.Geometry.Residues
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {F : Type} [Field F]
  {X Y : Plane K → F} {c : F} {g : Turn K} {x y z w u v : Plane K}


theorem level_ne_zero (hc : c ≠ 0) (level : ∀ i ∈ P, X i * Y i = c)
    (hx : x ∈ P) : X x ≠ 0 := by
  intro h
  exact hc ((level x hx).symm.trans (by rw [h,zero_mul]))

theorem level_joint (hc : c ≠ 0) (level : ∀ i ∈ P, X i * Y i = c)
    (hx : x ∈ P) (hy : y ∈ P) (e : X x = X y) : (X x,Y x) = (X y,Y y) := by
  refine Prod.ext e (mul_left_cancel₀ (level_ne_zero hc level hx) ?_)
  change X x * Y x = X x * Y y
  rw [level x hx,e,level y hy]

private theorem gap_level (level : ∀ i ∈ P, X i * Y i = c)
    (hx : x ∈ P) (hy : y ∈ P) :
    (Y x - Y y) * (X x * X y) = (X y - X x) * c := by
  linear_combination X y * level x hx - X x * level y hy

theorem ratio_cases (hc : c ≠ 0) (level : ∀ i ∈ P, X i * Y i = c)
    (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) (hw : w ∈ P)
    (h : (X x-X y)*(Y x-Y y) = (X z-X w)*(Y z-Y w)) :
    X x * X z = X y * X w ∨ X x * X w = X y * X z := by
  suffices (X x * X z - X y * X w) * (X x * X w - X y * X z) = 0 by
    simpa only [mul_eq_zero,sub_eq_zero] using this
  apply mul_right_cancel₀ hc
  rw [zero_mul]
  linear_combination
    (X x-X y)*(X z*X w)*gap_level level hx hy -
    (X z-X w)*(X x*X y)*gap_level level hz hw -
    (X x*X y)*(X z*X w)*h

private theorem secant (par : Parallel P id X X)
    (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) (hw : w ∈ P) (hu : u ∈ P) (hv : v ∈ P)
    (h : Hit g x z) (j : Hit g y w) (k : Hit g u v) (ne : X x ≠ X y) :
    (X z-X w)*(X x-X u) = (X z-X v)*(X x-X y) := by
  obtain ⟨a,b,n,law⟩ := par g
  have e := law x hx y hy z hz w hw h j
  have f := law x hx u hu z hz v hv h k
  have nb : b ≠ 0 := by
    intro hb
    rw [hb,zero_mul] at e
    exact mul_ne_zero (n.resolve_right (not_not.mpr hb)) (sub_ne_zero.mpr ne) e.symm
  apply mul_left_cancel₀ nb
  linear_combination (X x-X u)*e - (X x-X y)*f

set_option maxHeartbeats 600000 in
theorem level_two (hc : c ≠ 0) (level : ∀ i ∈ P, X i * Y i = c) (rules : Rules P X Y)
    (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) (hw : w ∈ P) (hu : u ∈ P) (hv : v ∈ P)
    (h : Hit g x z) (j : Hit g y w) (k : Hit g u v)
    (ne : X x ^ 2 ≠ X y ^ 2) (nw : X z ≠ X w)
    (mark : X x * X z = X y * X w) :
    (X u,Y u) = (X x,Y x) ∨ (X u,Y u) = (X y,Y y) := by
  have nx : X x ≠ X y := fun e => ne (congrArg (· ^ 2) e)
  have ny : Y x ≠ Y y := by
    intro e
    have t := gap_level level hx hy
    rw [e,sub_self,zero_mul] at t
    exact mul_ne_zero (sub_ne_zero.mpr nx.symm) hc t.symm
  by_cases ex : X u = X x
  · exact Or.inl (level_joint hc level hu hx ex)
  by_cases ey : X u = X y
  · exact Or.inr (level_joint hc level hu hy ey)
  have sx := secant rules.directX hx hy hz hw hu hv h j k nx
  have sy := secant rules.directY hx hy hz hw hu hv h j k ny
  have t : (X z-X w)*(X x-X u)*(X v*X y) = (X z-X v)*(X x-X y)*(X w*X u) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hc)
    calc
      _ = ((Y z-Y w)*(X z*X w))*((Y x-Y u)*(X x*X u))*(X v*X y) := by
        rw [gap_level level hz hw,gap_level level hx hu]
        ring
      _ = ((Y z-Y w)*(Y x-Y u))*(X z*X w*X x*X u*X v*X y) := by ring
      _ = ((Y z-Y v)*(X z*X v))*((Y x-Y y)*(X x*X y))*(X w*X u) := by rw [sy]; ring
      _ = _ := by rw [gap_level level hz hv,gap_level level hx hy]; ring
  rw [← sx] at t
  have e := mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr nw) (sub_ne_zero.mpr (Ne.symm ex))) t
  have e' : X z*X y = X w*X x := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm ey))
    linear_combination X y*sx - (X x-X y)*e
  exfalso
  apply ne
  apply mul_right_cancel₀ (level_ne_zero hc level hz)
  linear_combination X x*mark - X y*e'

#print axioms ratio_cases
#print axioms level_two

end Erdos657.Geometry.Residues
