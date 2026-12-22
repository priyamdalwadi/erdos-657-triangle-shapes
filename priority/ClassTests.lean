import DigitStep

/-!
# Three distance lists as one test for membership in a leading-digit class
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} {P T : Finset (Plane K)} {C J L : ℕ}

variable {S A U : Finset (Plane K)} {M : ℕ} {x y : Plane K}

def NearBlock (S : Finset (Plane K)) (M J : ℕ) (A U : Finset (Plane K)) : Prop :=
  U ⊆ S ∧ S.card ≤ U.card*M ∧ (U \ A).card*J ≤ S.card

def SeparateOn (A : Finset (Plane K)) (x y : Plane K) : Prop :=
  ∀ z ∈ A, ∀ w ∈ A, lengthLabel x z ≠ lengthLabel y w

theorem overlap_one (h : NearBlock S M (2*J) A U) (e : SeparateOn A x y) :
    (rowSet U x ∩ rowSet U y).card*J ≤ S.card := by
  let R := U \ A
  have sub : rowSet U x ∩ rowSet U y ⊆ rowSet R x ∪ rowSet R y := by
    intro l hl
    obtain ⟨a,b⟩ := mem_inter.mp hl
    obtain ⟨z,hz,rfl⟩ := mem_image.mp a
    obtain ⟨w,hw,eq⟩ := mem_image.mp b
    by_cases h₁ : z ∈ A
    · have h₂ : w ∉ A := fun h₂ => e z h₁ w h₂ eq.symm
      exact mem_union_right _ (mem_image.mpr ⟨w,mem_sdiff.mpr ⟨hw,h₂⟩,eq⟩)
    exact mem_union_left _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hz,h₁⟩))
  have small : (rowSet U x ∩ rowSet U y).card ≤ R.card + R.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  exact (Nat.mul_le_mul_right J small).trans (by rw [← two_mul,mul_assoc,mul_left_comm]; exact
    (show R.card*(2*J) ≤ S.card from h.2.2))

abbrev Trio (K : Subfield ℝ) := Finset (Plane K) × Finset (Plane K) × Finset (Plane K)

def trial (u : Trio K) (x : Plane K) :=
  rowSet u.1 x ×ˢ rowSet u.2.1 x ×ˢ rowSet u.2.2 x

def Large (S : Finset (Plane K)) (M : ℕ) (u : Trio K) :=
  ∀ U ∈ [u.1,u.2.1,u.2.2].toFinset, U ⊆ S ∧ S.card ≤ U.card*M

variable {u : Trio K}

theorem trial_size (h : Large S M u) (hp : Proper P) (sub : S ⊆ P) (hx : x ∈ S) :
    trial u x ⊆ allLabels P ×ˢ allLabels P ×ˢ allLabels P ∧
      S.card^3 ≤ (trial u x).card*M^3 := by
  have row (T) (ht : T ∈ [u.1,u.2.1,u.2.2].toFinset) :
      rowSet T x ⊆ allLabels P ∧ S.card ≤ (rowSet T x).card*M := by
    obtain ⟨ts,hm⟩ := h T ht
    constructor
    · intro l hl
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hl
      exact label_mem (sub hx) (sub (ts hz))
    · unfold rowSet
      rw [card_image_of_injOn (fun _ ha _ hb => proper_label hp x (sub hx)
        (sub (ts ha)) (sub (ts hb)))]
      exact hm
  obtain ⟨a,h₁⟩ := row u.1 (by simp)
  obtain ⟨b,h₂⟩ := row u.2.1 (by simp)
  obtain ⟨c,h₃⟩ := row u.2.2 (by simp)
  refine ⟨fun _ h => ?_,?_⟩
  · obtain ⟨ha,hb⟩ := mem_product.mp h
    exact mem_product.mpr ⟨a ha,mem_product.mpr
      ⟨b (mem_product.mp hb).1,c (mem_product.mp hb).2⟩⟩
  simp only [trial,card_product]
  rw [show S.card^3 = S.card*(S.card*S.card) by ring]
  exact (Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ h₃)).trans_eq (by ring)

theorem trial_inter (h : Large S M u) (sep : ∃ U ∈ [u.1,u.2.1,u.2.2].toFinset,
    (rowSet U x ∩ rowSet U y).card*J ≤ S.card) :
    (trial u x ∩ trial u y).card*J ≤ S.card^3 := by
  let I (U : Finset (Plane K)) := rowSet U x ∩ rowSet U y
  have eq : trial u x ∩ trial u y = I u.1 ×ˢ I u.2.1 ×ˢ I u.2.2 := by
    ext
    simp only [trial,I,mem_inter,mem_product]
    tauto
  have bd (T) (ht : T ∈ [u.1,u.2.1,u.2.2].toFinset) : (I T).card ≤ S.card :=
    (card_le_card inter_subset_left).trans (card_image_le.trans (card_le_card (h T ht).1))
  have h₁ := bd u.1 (by simp)
  have h₂ := bd u.2.1 (by simp)
  have h₃ := bd u.2.2 (by simp)
  rw [eq,card_product,card_product]
  obtain ⟨T,ht,h₀⟩ := sep
  change (I T).card*J ≤ S.card at h₀
  simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · have hh := Nat.mul_le_mul h₀ (Nat.mul_le_mul h₂ h₃)
    linarith only [hh]
  · have hh := Nat.mul_le_mul h₁ (Nat.mul_le_mul h₀ h₃)
    linarith only [hh]
  · have hh := Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ h₀)
    linarith only [hh]

#print axioms overlap_one
#print axioms trial_inter
end Erdos657.Lower.LocalSites
