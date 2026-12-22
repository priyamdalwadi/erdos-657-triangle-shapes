import BandIncompatible
import ZoomNet

/-! # Extracting separated, oriented populations from a strip and its complement -/

noncomputable section
namespace Erdos657.Geometry.Bands
open Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {X : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {g : Turn K} {p : Quad K}
  {M C H J D : ℕ} {r d δ B η ε : ℝ}


variable {Z : Plane K → ℂ} {a : Plane K → Plane K}
  {S : Finset (Plane K)} {b c u : ℂ} {x y : Plane K}

variable {U V : Finset (Plane K)} {h τ : ℝ} {I : ℕ}


def quadrant (z : ℂ) : Bool × Bool := (decide (0 ≤ z.re),decide (0 ≤ z.im))

theorem same_side {u v : ℂ} (eq : quadrant u = quadrant v) : ‖u‖ ≤ ‖v+u‖ := by
  have pos {a b : ℝ} (e : 0 ≤ a ↔ 0 ≤ b) : 0 ≤ a*b := by
    by_cases k : 0 ≤ a
    · exact mul_nonneg k (e.mp k)
    exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge k) (le_of_not_ge (mt e.mpr k))
  simp only [quadrant,Prod.mk.injEq,decide_eq_decide] at eq
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im]
  nlinarith only [pos eq.1,pos eq.2,sq_nonneg v.re,sq_nonneg v.im]

theorem largest_class {α : Type} [DecidableEq α] (q : Plane K → α) (ne : S.Nonempty) :
    ∃ T ⊆ S, T.Nonempty ∧ S.card ≤ (S.image q).card*T.card ∧
      ∀ x ∈ T, ∀ y ∈ T, q x = q y := by
  let F i := S.filter fun x => q x = i
  obtain ⟨i,hi,maxi⟩ := exists_max_image (S.image q) (fun i => (F i).card) (ne.image q)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  refine ⟨F (q x),filter_subset _ _,⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩,?_,fun x hx y hy =>
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩
  have maps : Set.MapsTo q (S : Set (Plane K)) ↑(S.image q) := fun _ h => mem_image_of_mem _ h
  rw [card_eq_sum_card_fiberwise maps]
  exact (sum_le_sum maxi).trans_eq (by simp)

def SmallDisk (X : Plane K → ℂ) (S : Finset (Plane K)) (d : ℝ) :=
  ∀ x ∈ S, ∀ y ∈ S, ‖X y-X x‖ ≤ d

def OneSide (Z : Plane K → ℂ) (S : Finset (Plane K)) :=
  ∀ x ∈ S, ∀ y ∈ S, ‖Z x‖ ≤ ‖Z y+Z x‖

theorem side_disk (B d : ℝ) (hb : 0 < B) (hd : 0 < d) :
    ∃ N : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K), P.Nonempty →
      ∀ X Z : Plane K → ℂ, (∀ x ∈ P, ‖X x‖ ≤ B) →
      ∃ U ⊆ P, U.Nonempty ∧ P.card ≤ N*U.card ∧ SmallDisk X U d ∧ OneSide Z U := by
  obtain ⟨N,net⟩ := Zoom.disk_net (d/(2*B)) (by positivity)
  refine ⟨N*4,?_⟩
  intro K P ne X Z box
  obtain ⟨q,u,width,near⟩ := net P X 0 B hb (fun x hx => by simpa using box x hx)
  let f x := (q x,quadrant (Z x))
  have sub : P.image f ⊆ P.image q ×ˢ (univ : Finset (Bool × Bool)) :=
    image_subset_iff.mpr fun _ h => mem_product.mpr ⟨mem_image_of_mem _ h,mem_univ _⟩
  have size : (P.image f).card ≤ N*4 := (card_le_card sub).trans (by
    rw [card_product]
    simpa using Nat.mul_le_mul_right 4 width)
  obtain ⟨U,sub,ne,sz,eq⟩ := largest_class f ne
  refine ⟨U,sub,ne,sz.trans (Nat.mul_le_mul_right _ size),?_,fun _ hx _ hy =>
    same_side (congrArg Prod.snd (eq _ hx _ hy))⟩
  intro x hx y hy
  have k : q x = q y := congrArg Prod.fst (eq _ hx _ hy)
  have e := near x (sub hx)
  rw [k,norm_sub_rev] at e
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (near y (sub hy)) e).trans_eq (by field_simp; ring))

#print axioms side_disk
end Erdos657.Geometry.Bands
