import IsleReturn
import IsleAngle

/-!
# Two separated populations at arbitrary relative scales

Either a large rectangle of cross edges has squared distances in a
disk of diameter proportional to the product of the two radii, or
there are many internal comparisons on the first population. On
each such comparison both split coordinates have small relative
displacement error.
-/

noncomputable section
namespace Erdos657.Geometry.Tube
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open Erdos657.Geometry.Residues Erdos657.Derivative
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {X Y : Plane K → ℂ}
  {D : ℕ} {a b : ℝ} {o e : Plane K}

def Rectangle (P U V : Finset (Plane K)) (X Y : Plane K → ℂ) (w : ℝ) (D : ℕ) : Prop :=
  ∃ A ⊆ U, ∃ B ⊆ V, P.card ≤ D*A.card ∧ P.card ≤ D*B.card ∧
    ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ A, ∀ t ∈ B, ‖wedge X Y x y - wedge X Y z t‖ ≤ w

def slow (U : Finset (Plane K)) (X Y : Plane K → ℂ) (d h : ℝ) :=
  (cycles U U).filter fun p => p.1.1 ≠ p.1.2 ∧ Sliding X p d h ∧ Sliding Y p d h

theorem rectangle (dis : Disjoint U V) (du : Disk X Y U o a) (dv : Disk X Y V e b)
    (u : Clump P U (pinned X Y U o e) (4*a*b) D)
    (v : Clump P V (pinned X Y U o e) (4*a*b) D) :
    Rectangle P U V X Y (76*a*b) D := by
  obtain ⟨A,sa,ha,ca⟩ := u
  obtain ⟨B,sb,hb,cb⟩ := v
  refine ⟨A,sa,B,sb,ha,hb,?_⟩
  intro x hx y hy z hz t ht
  have l := ca x hx z hz
  have m := cb y hy t ht
  have fy : y ∉ U := fun h => disjoint_left.mp dis h (sb hy)
  have ft : t ∉ U := fun h => disjoint_left.mp dis h (sb ht)
  simp only [pinned,sa hx,sa hz,fy,ft,ite_true,ite_false] at l m
  have v := (norm_sub_le _ _).trans (add_le_add l m)
  have w := (norm_sub_le _ _).trans (add_le_add (wedge_error du dv (sa hx) (sb hy))
    (wedge_error du dv (sa hz) (sb ht)))
  have h := (norm_sub_le _ _).trans (add_le_add v w)
  convert h using 2 <;> ring

theorem isle_zoom (C I : ℕ) :
    ∃ D n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P U V : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    U ⊆ P → V ⊆ P → Disjoint U V → P.card ≤ I*U.card → P.card ≤ I*V.card →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec) (o e : Plane K) (a b d : ℝ),
    let X := horizontal σ s t
    let Y := vertical σ s t
    0 < a → 0 < b → Disk X Y U o a → Disk X Y V e b →
    d+a+b ≤ ‖X e-X o‖ → d+a+b ≤ ‖Y e-Y o‖ →
    Rectangle P U V X Y (76*a*b) D ∨
    P.card^3 ≤ 16*I^8*C^2 * (slow U X Y d (2*(a+b))).card := by
  let M := 2*(I^4*C)
  obtain ⟨D,n,h⟩ := cross_alternative C I (2*M)
  refine ⟨D,n,?_⟩
  intro K P U V hn hp hd hu hv dis su sv σ s t o e a b d X Y ha hb du dv dx dy
  have prod (x) (_ : x ∈ P) (y) (_ : y ∈ P) (z) (_ : z ∈ P) (w) (_ : w ∈ P)
      (eq : len (x,y) = len (z,w)) : wedge X Y x y = wedge X Y z w := by
    unfold wedge X Y
    rw [embedded_product,embedded_product,eq]
  rcases h K P U V hn hp hd hu hv dis su sv (pinned X Y U o e) (4*a*b)
    (by positivity) (fun _ p => pinned_shift hu hv dis du dv prod p) with h|h
  · exact Or.inl (rectangle dis du dv h.1 h.2)
  have ret := cross_return (D := M) hp hu hv dis h
  rw [show 4*M^2 = 16*I^8*C^2 by unfold M; ring] at ret
  refine Or.inr (ret.trans (Nat.mul_le_mul_left _ (card_le_card ?_)))
  intro q hq
  obtain ⟨p,ne,_⟩ := mem_filter.mp hq
  obtain ⟨act,act'⟩ := tracks σ s t
  exact mem_filter.mpr ⟨p,ne,
    sliding dis act (fun x h => (du x h).1) (fun y h => (dv y h).1) dx hq,
    sliding dis act' (fun x h => (du x h).2) (fun y h => (dv y h).2) dy hq⟩

#print axioms isle_zoom
end Erdos657.Geometry.Tube
