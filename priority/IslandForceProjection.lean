import IslandForceCore
import GridTube

/-!
# A visible split bounds the number of joint labels

Project along the differential of the product at the chord between the
two populations. For two cross edges of equal length, their endpoint
projection differences agree up to the maximal deviation of the chords
times the two within-population displacements. This estimate applies at
any split with an arbitrary prescribed scale for every source pair.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {E L : Finset (Plane K × Plane K)}
  {C R H D I : ℕ} {S : Finset (Quad K)} {p : Quad K}
  {α β ι : Type}

variable {X Y : Plane K → ℂ} {u v : ℂ} {δ : ℝ} {x y z w : Plane K}
  {q : Plane K → α} {σ : complexField K →+* ℂ} {s t : Vec}

def proj (X Y : Plane K → ℂ) (u v : ℂ) (x : Plane K) := v*X x + u*Y x

def span (X Y : Plane K → ℂ) (x y : Plane K) := ‖X y-X x‖ + ‖Y y-Y x‖

def parallel (U V : Finset (Plane K)) (X Y : Plane K → ℂ) (u v : ℂ) (δ : ℝ) :=
  ∀ x ∈ U, ∀ y ∈ V, ‖X y-X x-u‖ ≤ δ ∧ ‖Y y-Y x-v‖ ≤ δ

theorem project_error (h : ‖Y y-Y x-v‖ ≤ δ) (h' : ‖X w-X z-u‖ ≤ δ)
    (eq : (X y-X x)*(Y y-Y x) = (X w-X z)*(Y w-Y z)) :
    ‖proj X Y u v z-proj X Y u v x‖ ≤
      ‖proj X Y u v w-proj X Y u v y‖ + δ*(span X Y x z + span X Y y w) := by
  let p := proj X Y u v
  let a := Y y-Y x-v
  let b := X w-X z-u
  have id : p z-p x = (p w-p y) +
      (a*((X w-X y)-(X z-X x))+b*((Y w-Y y)-(Y z-Y x))) := by
    unfold p a b proj
    linear_combination eq
  have bound : ‖a*((X w-X y)-(X z-X x))+b*((Y w-Y y)-(Y z-Y x))‖ ≤
      δ*(span X Y x z+span X Y y w) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    have hd : 0 ≤ δ := (norm_nonneg _).trans h
    exact (add_le_add (mul_le_mul h (norm_sub_le _ _) (norm_nonneg _) hd)
      (mul_le_mul h' (norm_sub_le _ _) (norm_nonneg _) hd)).trans_eq (by unfold span; ring)
  change ‖p z-p x‖ ≤ _
  rw [id]
  exact (norm_add_le _ _).trans (add_le_add le_rfl bound)

def Visible (U V : Finset (Plane K)) (q : Plane K → α)
    (X Y : Plane K → ℂ) (u v : ℂ) (δ : ℝ) :=
  ∀ x ∈ U, ∀ z ∈ U, q x ≠ q z → ∀ y ∈ V, ∀ w ∈ V, q y = q w →
    ‖proj X Y u v w-proj X Y u v y‖ + δ*(span X Y x z + span X Y y w) <
      ‖proj X Y u v z-proj X Y u v x‖

def Decodes (U V : Finset (Plane K)) (q : Plane K → α) :=
  ∀ x ∈ U, ∀ z ∈ U, ∀ y ∈ V, ∀ w ∈ V,
    len (x,y) = len (z,w) → q y = q w → q x = q z

theorem Visible.decodes
    (h : Visible U V q (horizontal σ s t) (vertical σ s t) u v δ)
    (near : parallel U V (horizontal σ s t) (vertical σ s t) u v δ) :
    Decodes U V q := by
  intro x hx z hz y hy w hw eq same
  by_contra ne
  refine (h x hx z hz ne y hy w hw same).not_ge
    (project_error (near _ hx _ hy).2 (near _ hz _ hw).1 ?_)
  rw [show horizontal σ s t y-horizontal σ s t x = -(horizontal σ s t x-horizontal σ s t y)
    by ring,show vertical σ s t y-vertical σ s t x = -(vertical σ s t x-vertical σ s t y)
    by ring,show horizontal σ s t w-horizontal σ s t z = -(horizontal σ s t z-horizontal σ s t w)
    by ring,show vertical σ s t w-vertical σ s t z = -(vertical σ s t z-vertical σ s t w)
    by ring, neg_mul_neg,neg_mul_neg,embedded_product,embedded_product,eq]

theorem Decodes.realized_bound [DecidableEq α] (dec : Decodes U V q) (d : K) :
    (realized (U ×ˢ V) q d).card ≤ (V.image q).card := by
  apply card_le_card_of_injOn Prod.snd
  · intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    exact mem_image_of_mem _ (mem_product.mp (mem_filter.mp he).1).2
  intro p hp r hr hs
  obtain ⟨⟨x,y⟩,a,rfl⟩ := mem_image.mp hp
  obtain ⟨⟨z,w⟩,b,rfl⟩ := mem_image.mp hr
  obtain ⟨a,da⟩ := mem_filter.mp a
  obtain ⟨b,db⟩ := mem_filter.mp b
  obtain ⟨hx,hy⟩ := mem_product.mp a
  obtain ⟨hz,hw⟩ := mem_product.mp b
  exact Prod.ext (dec x hx z hz y hy w hw (da.trans db.symm) hs) hs

set_option maxHeartbeats 750000 in
theorem visible_forces (C R : ℕ) (hr : 0 < R) :
    ∃ n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ U ⊆ P, ∀ V ⊆ P, Disjoint U V →
    ∀ (α : Type) [DecidableEq α] (q : Plane K → α),
    (∀ x ∈ P, R^2*(P.filter fun y => q x = q y).card ≤ P.card) →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec),
    let X := horizontal σ s t
    let Y := vertical σ s t
    ∀ u v : ℂ, ∀ δ : ℝ, parallel U V X Y u v δ → Visible U V q X Y u v δ →
    ∀ I D H : ℕ, P.card ≤ I*U.card → P.card ≤ I*V.card → (V.image q).card ≤ D →
    24404834*H*((I^2)^2*D*C) ≤ R^3 →
    P.card^3 ≤ 2*((I^2)^2*D*C)*(richPart (block (U ×ˢ V) q) H).card := by
  obtain ⟨n,f⟩ := cut_forces C R hr
  refine ⟨n,?_⟩
  intro K P hn hp hd U hu V hv dis α inst q thin σ s t X Y u v δ near vis I D H su sv size limit
  refine f K P hn hp hd α q (collision_upper P q thin) _ (product_subset_product hu hv) ?_
    (I^2) D H ?_ ?_ limit
  · intro e he
    obtain ⟨hx,hy⟩ := mem_product.mp he
    exact fun eq => disjoint_left.mp dis hx (eq.symm ▸ hy)
  · rw [card_product]
    exact (show P.card^2 ≤ I*U.card*(I*V.card) by rw [sq]; exact Nat.mul_le_mul su sv).trans_eq
      (by ring)
  · exact fun d => ((Visible.decodes vis near).realized_bound d).trans size

#print axioms visible_forces
end Erdos657.Geometry.IslandForce
