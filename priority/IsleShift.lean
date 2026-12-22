import TubeCount
import Islands
import TwinPairs

/-!
# Pinned products on opposite disks

Subtract the one-variable terms in the squared distance across two
disks. The remaining bilinear error is controlled by the product of
the two radii, including when the disks have very different sizes.
-/

noncomputable section
namespace Erdos657.Geometry.Tube
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open Erdos657.Geometry.Residues
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {X Y : Plane K → ℂ}
  {C I J : ℕ} {a b r : ℝ} {o e : Plane K}

def wedge (X Y : Plane K → ℂ) (x y : Plane K) := (X x-X y)*(Y x-Y y)

def pinned (X Y : Plane K → ℂ) (U : Finset (Plane K)) (o e x : Plane K) :=
  if x ∈ U then wedge X Y x e else -wedge X Y o x

def Disk (X Y : Plane K → ℂ) (U : Finset (Plane K)) (o : Plane K) (a : ℝ) : Prop :=
  ∀ x ∈ U, ‖X x-X o‖ ≤ a ∧ ‖Y x-Y o‖ ≤ a

theorem wedge_error (du : Disk X Y U o a) (dv : Disk X Y V e b)
    {x y} (hx : x ∈ U) (hy : y ∈ V) :
    ‖wedge X Y x e + wedge X Y o y - wedge X Y o e - wedge X Y x y‖ ≤ 2*a*b := by
  have eq : wedge X Y x e + wedge X Y o y - wedge X Y o e - wedge X Y x y =
      (X x-X o)*(Y y-Y e) + (Y x-Y o)*(X y-X e) := by unfold wedge; ring
  obtain ⟨h,k⟩ := du x hx
  obtain ⟨l,m⟩ := dv y hy
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul h m (norm_nonneg _) ((norm_nonneg _).trans h))
    (mul_le_mul k l (norm_nonneg _) ((norm_nonneg _).trans k))).trans_eq (by ring)

theorem pinned_shift (hu : U ⊆ P) (hv : V ⊆ P) (dis : Disjoint U V)
    (du : Disk X Y U o a) (dv : Disk X Y V e b)
    (prod : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, ∀ w ∈ P, len (x,y) = len (z,w) →
      wedge X Y x y = wedge X Y z w)
    {p : Quad K} (h : p ∈ twinPairs U V) :
    Close (pinned X Y U o e) (4*a*b) p := by
  obtain ⟨hx,hy,hz,hw,hl⟩ := twinPairs_mem h
  have eq := prod _ (hu hx) _ (hv hy) _ (hu hz) _ (hv hw) hl
  have fy : p.1.2 ∉ U := fun h => disjoint_left.mp dis h hy
  have fw : p.2.1 ∉ U := fun h => disjoint_left.mp dis h hw
  have bound := (norm_sub_le _ _).trans
    (add_le_add (wedge_error du dv hz hw) (wedge_error du dv hx hy))
  simp only [Close,pinned,hx,hz,fy,fw,ite_true,ite_false]
  rw [eq] at bound
  convert bound using 2 <;> ring

theorem cross_lower (hu : U ⊆ P) (hv : V ⊆ P) (dis : Disjoint U V)
    (hd : (distances P).card ≤ C * P.card) (hn : 0 < P.card)
    (su : P.card ≤ I*U.card) (sv : P.card ≤ I*V.card) :
    P.card^3 ≤ I^4*C*(twinPairs U V).card := by
  have many : (U.card * V.card)^2 ≤ (distances P).card * (twinPairs U V).card := by
    have inj : Function.Injective (rev (K := K)) := Function.LeftInverse.injective rev_rev
    rw [twinPairs,card_image_of_injective _ inj,← card_product]
    apply couples_lower (product_subset_product hu hv)
    exact fun _ h he => disjoint_left.mp dis (mem_product.mp h).1
      (he.symm ▸ (mem_product.mp h).2)
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ = (P.card * P.card)^2 := by ring
    _ ≤ (I*U.card * (I*V.card))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul su sv) _
    _ = I^4*(U.card * V.card)^2 := by ring
    _ ≤ I^4*((C*P.card)*(twinPairs U V).card) :=
      Nat.mul_le_mul_left _ (many.trans (Nat.mul_le_mul_right _ hd))
    _ = _ := by ring

#print axioms pinned_shift
#print axioms cross_lower
end Erdos657.Geometry.Tube
