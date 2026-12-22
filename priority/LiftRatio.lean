import FlexData

/-!
# Recovering the two signed coefficients from product identities

The input preserves positive equalities of products of differences. No
injectivity is assumed here. A vertical relation is allowed when the
first-coordinate differences all vanish.
-/

noncomputable section
namespace Erdos657.Geometry.Arrays
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {K : Subfield ℝ} {U : Finset (Plane K)} {I : Finset (Plane K → Vec)}
  {E : Finset (PairSite K)} {C N : ℕ} {R ε ρ : ℝ}

variable {F : Type} [Field F]

def Products (D : F → Prop) (φ : F → ℂ) : Prop :=
  ∀ a, D a → ∀ b, D b → ∀ c, D c → ∀ d, D d →
  ∀ e, D e → ∀ f, D f → ∀ g, D g → ∀ h, D h →
    (a-b)*(c-d) = (e-f)*(g-h) →
    (φ a-φ b)*(φ c-φ d) = (φ e-φ f)*(φ g-φ h)

def Law (D : F → Prop) (φ : F → ℂ) (t : F) (a b : ℂ) :=
  ∀ x, D x → ∀ y, D y → ∀ z, D z → ∀ w, D w →
    z-w = t*(x-y) → b * (φ z - φ w) = a * (φ x - φ y)

variable {D : F → Prop} {φ : F → ℂ} {t : F} {a b : ℂ}

theorem Law.neg (h : Law D φ t a b) : Law D φ (-t) (-a) b := by
  intro x hx y hy z hz w hw he
  rw [h y hy x hx z hz w hw (by rw [he]; ring)]
  ring

theorem Law.zero : Law D φ 0 0 1 := by
  intro x _ y _ z _ w _ he
  rw [zero_mul] at he
  rw [sub_eq_zero.mp he,sub_self,mul_zero,zero_mul]

theorem Products.law (h : Products D φ) (t : F) :
    ∃ a b : ℂ, ‖a‖+‖b‖=1 ∧ Law D φ t a b := by
  by_cases avail : ∃ x, D x ∧ ∃ y, D y ∧ ∃ z, D z ∧ ∃ w, D w ∧
      z-w = t*(x-y) ∧ φ x ≠ φ y
  · obtain ⟨x,hx,y,hy,z,hz,w,hw,e,n⟩ := avail
    let c := ‖φ z-φ w‖ + ‖φ x-φ y‖
    have hc : 0 < c := add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr (sub_ne_zero.mpr n))
    refine ⟨(φ z-φ w)/c,(φ x-φ y)/c,?_,?_⟩
    · rw [norm_div,norm_div,← add_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
      exact div_self hc.ne'
    intro i hi j hj k hk l hl eq
    have p := h x hx y hy k hk l hl z hz w hw i hi j hj (by rw [eq,e]; ring)
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,p]
  refine ⟨1,0,by simp,?_⟩
  intro x hx y hy z hz w hw e
  have he : φ x = φ y :=
    Classical.byContradiction fun n => avail ⟨x,hx,y,hy,z,hz,w,hw,e,n⟩
  rw [he,sub_self,mul_zero,zero_mul]

private def positiveSide (t : complexField K) :=
  (0 < (t : ℂ).re ∨ ((t : ℂ).re = 0 ∧ 0 < (t : ℂ).im))

private theorem side_neg (t : complexField K) (h : t ≠ 0) :
    positiveSide (-t) ↔ ¬ positiveSide t := by
  have he : (t : ℂ).re ≠ 0 ∨ (t : ℂ).im ≠ 0 := by
    by_contra! e
    exact h (Subtype.ext (Complex.ext e.1 e.2))
  simp only [positiveSide,Subfield.coe_neg,Complex.neg_re,Complex.neg_im]
  grind

theorem signed_law {D : complexField K → Prop} {φ : complexField K → ℂ}
    (h : Products D φ) :
    ∃ a b : complexField K → ℂ, (∀ t, ‖a t‖+‖b t‖=1) ∧
      (∀ t, a (-t) = -a t ∧ b (-t) = b t) ∧ ∀ t, Law D φ t (a t) (b t) := by
  choose A B n law using h.law
  let a (t : complexField K) := if t = 0 then 0 else if positiveSide t then A t else -A (-t)
  let b (t : complexField K) := if t = 0 then 1 else if positiveSide t then B t else B (-t)
  refine ⟨a,b,?_,?_,?_⟩
  · intro t
    by_cases ht : t = 0
    · simp [a,b,ht]
    by_cases he : positiveSide t <;> simp [a,b,ht,he,n]
  · intro t
    by_cases ht : t = 0
    · simp [a,b,ht]
    by_cases he : positiveSide t <;> simp [a,b,ht,side_neg t ht,he]
  intro t
  by_cases ht : t = 0
  · subst t
    simpa [a,b] using (Law.zero (D := D) (φ := φ))
  by_cases he : positiveSide t
  · simpa [a,b,ht,he] using law t
  simpa [a,b,ht,he] using (law (-t)).neg

#print axioms signed_law

end Erdos657.Geometry.Arrays
