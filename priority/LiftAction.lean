import LiftRatio

/-!
# Recovering the motion action from a finite scalar lift
-/

noncomputable section
namespace Erdos657.Geometry.Arrays
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate WithZero

variable {K : Subfield ℝ} {U : Finset (Plane K)} {I : Finset (Plane K → Vec)}
  {E : Finset (PairSite K)} {C N : ℕ} {R ε ρ : ℝ}

variable {D : complexField K → Prop} {φ : complexField K → ℂ}
  {Z W : Plane K → complexField K} {c d : complexField K}
  {X : Plane K → Vec} {l m : ℂ}

theorem finite_action (prod : Products D φ)
    (mem : ∀ x ∈ U, D (Z x) ∧ D (W x))
    (sc : ∀ x y, Z x - Z y = c * complexCode (x-y) ∧
      W x - W y = d * complexCode (mirror (x-y)))
    (norm : Core.Normalized U R X)
    (diff : ∀ x ∈ U, ∀ y ∈ U,
      (X x).1 - (X y).1 = l*(φ (Z x)-φ (Z y)) ∧
      (X x).2 - (X y).2 = m*(φ (W x)-φ (W y))) :
    Admissible U R X := by
  refine ⟨norm,?_,?_⟩
  · intro x hx y hy z hz w hw h
    have value (a b : Plane K) : (Z b-Z a)*(W b-W a) =
        c*d*complexCode (lengthLabel a b,0) := by
      rw [(sc b a).1,(sc b a).2,lengthLabel,← norm_product,complexCode_cmul]
      ring
    have e : (Z x-Z y)*(W x-W y) = (Z z-Z w)*(W z-W w) := by
      rw [← neg_sub (Z y),← neg_sub (W y),← neg_sub (Z w),← neg_sub (W w),
        neg_mul_neg,neg_mul_neg,value,value,h]
    have h' := prod _ (mem _ hx).1 _ (mem _ hy).1 _ (mem _ hx).2 _ (mem _ hy).2
      _ (mem _ hz).1 _ (mem _ hw).1 _ (mem _ hz).2 _ (mem _ hw).2 e
    rw [Rigidity.distSq,Rigidity.distSq,(diff x hx y hy).1,(diff x hx y hy).2,
      (diff z hz w hw).1,(diff z hz w hw).2,mul_mul_mul_comm l _ m,mul_mul_mul_comm l _ m,h']
  obtain ⟨a,b,hs,neg,law⟩ := signed_law prod
  refine ⟨fun g => a g.1,fun g => b g.1,fun g => hs g.1,?_,?_⟩
  · intro p
    simpa only [rev,spin_swap_fst p] using neg (spin p).1
  intro g hg x hx y hy z hz w hw h₁ h₂
  have eq₁ : Z z-Z w = g.1 * (Z x-Z y) := by
    rw [(sc z w).1,(sc x y).1,h₂.diff h₁,mul_left_comm]
  have eq₂ : W x-W y = g.1 * (W z-W w) := by
    rw [(sc x y).2,(sc z w).2,← turn_mirror hg h₁ h₂,mul_left_comm]
  have p₁ := law g.1 _ (mem _ hx).1 _ (mem _ hy).1 _ (mem _ hz).1 _ (mem _ hw).1 eq₁
  have p₂ := law g.1 _ (mem _ hz).2 _ (mem _ hw).2 _ (mem _ hx).2 _ (mem _ hy).2 eq₂
  rw [(diff z hz w hw).1,(diff z hz w hw).2,(diff x hx y hy).1,(diff x hx y hy).2]
  constructor
  · rw [mul_left_comm (b g.1),p₁,mul_left_comm]
  rw [mul_left_comm (a g.1),← p₂,mul_left_comm]

#print axioms finite_action
end Erdos657.Geometry.Arrays
