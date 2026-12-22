import PinPair

/-!
# Pinning products on a large joint fiber

Include zero among the squared length labels. For a representative
of each product value, all distances from that representative into the
joint fiber are distinct. Different products yield disjoint lists.
-/

noncomputable section
namespace Erdos657.Geometry.Residues
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {F : Type} [Field F]
  {X Y : Plane K → F} {C M D : ℕ}

def Atom (P : Finset (Plane K)) (X Y : Plane K → F) (x : Plane K) (D : ℕ) : Prop :=
  x ∈ P ∧ P.card ≤ D * (P.filter fun y => X y = X x ∧ Y y = Y x).card

def pinBound (C D : ℕ) := (C+1)*D

omit [Field F] in
theorem atom_of_subset {x : Plane K} (sub : U ⊆ P) (size : P.card ≤ M*U.card)
    (a : Atom U X Y x D) : Atom P X Y x (M*D) := by
  refine ⟨sub a.1,(size.trans (Nat.mul_le_mul_left M a.2)).trans ?_⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ sub)))

theorem unshift_heavy {a b : F}
    (h : Heavy P (fun x => X x-a) (fun x => Y x-b) D) : Heavy P X Y D := by
  simpa only [Heavy,sub_left_inj] using h

theorem pin_count {x : Plane K} (hp : Proper P) (hd : (distances P).card ≤ C*P.card)
    (h : Rules P X Y) (a : Atom P X Y x D) :
    (P.image fun y => (X y-X x)*(Y y-Y x)).card ≤ pinBound C D := by
  let T := P.image fun y => (X y-X x)*(Y y-Y x)
  let V := P.filter fun z => X z = X x ∧ Y z = Y x
  have pick (t) (ht : t ∈ T) : ∃ y ∈ P, (X y-X x)*(Y y-Y x) = t := mem_image.mp ht
  choose! z hz eq using pick
  have raw : T.card * V.card ≤ (allLabels P).card := by
    rw [← card_product]
    apply card_le_card_of_injOn fun t => lengthLabel (z t.1) t.2
    · intro t ht
      obtain ⟨ht₁,ht₂⟩ := mem_product.mp ht
      exact label_mem (hz _ ht₁) (mem_filter.mp ht₂).1
    intro t ht u hu he
    obtain ⟨ht₁,ht₂⟩ := mem_product.mp ht
    obtain ⟨hu₁,hu₂⟩ := mem_product.mp hu
    obtain ⟨ht',xt,yt⟩ := mem_filter.mp ht₂
    obtain ⟨hu',xu,yu⟩ := mem_filter.mp hu₂
    have id := h.prod _ (hz _ ht₁) _ ht' _ (hz _ hu₁) _ hu' he
    rw [xt,yt,xu,yu,eq _ ht₁,eq _ hu₁] at id
    refine Prod.ext id (proper_label hp _ (hz _ hu₁) ht' hu' ?_)
    change lengthLabel (z t.1) t.2 = lengthLabel (z u.1) u.2 at he
    rwa [id] at he
  have hn := card_pos.mpr (show P.Nonempty from ⟨x,a.1⟩)
  have labels : (allLabels P).card ≤ (C+1)*P.card := by
    rw [add_mul,one_mul]
    exact (card_insert_le _ _).trans (Nat.add_le_add hd hn)
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    T.card * P.card ≤ T.card * (D*V.card) := Nat.mul_le_mul_left _ a.2
    _ = T.card * V.card * D := by ring
    _ ≤ (C+1)*P.card*D := Nat.mul_le_mul_right _ (raw.trans labels)
    _ = pinBound C D * P.card := by unfold pinBound; ring

theorem pin_result {x y : Plane K} (hp : Proper P) (hd : (distances P).card ≤ C*P.card)
    (h : Rules P X Y) (a : Atom P X Y x M) (b : Atom P X Y y D)
    (hx : X y ≠ X x) (hy : Y y ≠ Y x) :
    (P.image fun t => (X t,Y t)).card ≤ pinBound C M * pinBound C D * 2 :=
  (two_pins P X Y hx hy).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (pin_count hp hd h a) (pin_count hp hd h b)))

theorem pin_level {x : Plane K} (hp : Proper P) (hd : (distances P).card ≤ C*P.card)
    (h : Rules P X Y) (a : Atom P X Y x D) (sub : V ⊆ P) (size : P.card ≤ M*V.card) :
    ∃ y ∈ V, P.card ≤ (M * pinBound C D) *
      (V.filter fun z => (X z-X x)*(Y z-Y x) = (X y-X x)*(Y y-Y x)).card := by
  let f := fun z => (X z-X x)*(Y z-Y x)
  have hn := card_pos.mpr (show P.Nonempty from ⟨x,a.1⟩)
  obtain ⟨t,_,ht⟩ := branch_fibre V (P.image f) f (size.trans_eq (mul_comm _ _)) hn
    (pin_count hp hd h a) (fun z hz => mem_image_of_mem f (sub hz))
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_mul_pos_right (hn.trans_le ht))
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  refine ⟨y,hy,?_⟩
  rw [mul_comm]
  change P.card ≤ (V.filter fun z => f z = f y).card * (M * pinBound C D)
  rwa [ey]

#print axioms pin_level
#print axioms pin_count
#print axioms pin_result

end Erdos657.Geometry.Residues
