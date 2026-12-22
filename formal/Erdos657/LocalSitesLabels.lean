import Erdos657.LocalSitesExact
import Erdos657.LocalSitesHigh

/-!
# A common label for recognized classes on many populations

One mark records all the named regions and the large classes recognized
inside them. The alphabet size depends only on the number of regions and
the global bound for the number of length labels.
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {α : Type*} {M B : ℕ}

/-- Every marked cell meeting A is contained in A. -/
def Known (mark : α → Fin M) (A : Finset α) : Prop :=
  ∀ x ∈ A, ∀ y, mark y = mark x → y ∈ A

theorem record_memberships (I : Finset (Finset α)) (hb : I.card ≤ B) :
    ∃ mark : α → Fin (2^B), ∀ A ∈ I, Known mark A := by
  have h : Fintype.card ↥I.powerset ≤ 2^B := by
    rw [Fintype.card_coe, card_powerset]
    exact Nat.pow_le_pow_right (by decide) hb
  let code (x : α) : I.powerset :=
    ⟨I.filter (fun A => x ∈ A),mem_powerset.mpr (filter_subset _ _)⟩
  let e := Fintype.equivFin ↥I.powerset
  let embed := Fin.castLEEmb h
  refine ⟨fun x => embed (e (code x)),?_⟩
  intro A ha x hx y he
  have eq := congrArg Subtype.val (e.injective (embed.injective he))
  have hy : A ∈ (code y).val := eq.symm ▸ (show A ∈ (code x).val from mem_filter.mpr ⟨ha,hx⟩)
  exact (mem_filter.mp hy).2

variable {K : Subfield ℝ} {P S : Finset (Plane K)} {C H : ℕ}

def lengthLabel (x y : Plane K) := Heron.sq (y-x)

def allLabels (P : Finset (Plane K)) := insert 0 (distances P)

theorem label_mem {x y : Plane K} (hx : x ∈ P) (hy : y ∈ P) :
    lengthLabel x y ∈ allLabels P := by
  by_cases he : x = y
  · rw [he]
    simp [lengthLabel,allLabels,Heron.sq]
  exact mem_insert_of_mem (mem_erase.mpr ⟨gap_nonzero (gap_mem hx hy he),
    mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,rfl⟩⟩)

theorem proper_label (hp : Proper P) (x : Plane K) (hx : x ∈ P) :
    Set.InjOn (lengthLabel x) P := by
  intro y hy z hz he
  by_cases h : x = y
  · by_contra h'
    have hn := gap_nonzero (gap_mem hx hz (show x ≠ z by rwa [h]))
    apply hn
    change lengthLabel x z = 0
    rw [← he,h]
    simp [lengthLabel,Heron.sq]
  by_cases h' : x = z
  · have hn := gap_nonzero (gap_mem hx hy h)
    exfalso
    apply hn
    change lengthLabel x y = 0
    rw [he,h']
    simp [lengthLabel,Heron.sq]
  exact hp x hx y hy z hz h h' he

def labelBound (B C H : ℕ) := 2^(B + B*familyBound (C*H+1) H)

def Reads (P S : Finset (Plane K)) (C H : ℕ) (mark : Plane K → Fin M) : Prop :=
  ∀ A : Finset (Plane K), Recognized S (allLabels P) lengthLabel (C*H+1) H A → Known mark A

theorem common_mark (hp : Proper P) (hd : (distances P).card ≤ C*P.card)
    (hn : 0 < P.card) (hH : 0 < H) (I : Finset (Finset (Plane K))) (hb : I.card ≤ B) :
    ∃ mark : Plane K → Fin (labelBound B C H), (∀ A ∈ I, Known mark A) ∧
      ∀ S ∈ I, S ⊆ P → P.card ≤ H*S.card → Reads P S C H mark := by
  have one (S : Finset (Plane K)) : ∃ F : Finset (Finset (Plane K)),
      F.card ≤ familyBound (C*H+1) H ∧ (S ⊆ P → P.card ≤ H*S.card →
      ∀ A, Recognized S (allLabels P) lengthLabel (C*H+1) H A → A ∈ F) := by
    by_cases hs : S ⊆ P ∧ P.card ≤ H*S.card
    · have pos := Nat.pos_of_mul_pos_left (hn.trans_le hs.2)
      have bound : (allLabels P).card ≤ (C*H+1)*S.card := by
        refine (card_insert_le _ _).trans ?_
        linarith only [hd,pos,Nat.mul_le_mul_left C hs.2]
      obtain ⟨F,hF,h⟩ := synchronized (Nat.succ_pos (C*H)) hH pos bound
        (fun _ hx _ hy => label_mem (hs.1 hx) (hs.1 hy))
        (fun x hx => (proper_label hp x (hs.1 hx)).mono hs.1)
      exact ⟨F,hF,fun _ _ => h⟩
    exact ⟨∅,Nat.zero_le _,fun h h' => (hs ⟨h,h'⟩).elim⟩
  choose F hF hf using one
  have size : (I ∪ I.biUnion F).card ≤ B + B*familyBound (C*H+1) H := by
    refine (card_union_le _ _).trans (Nat.add_le_add hb (card_biUnion_le.trans ?_))
    refine (sum_le_sum (fun S (_ : S ∈ I) => hF S)).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hb
  obtain ⟨mark,h⟩ := record_memberships _ size
  refine ⟨mark,fun A ha => h A (mem_union_left _ ha),?_⟩
  intro S hs sub big A ha
  exact h A (mem_union_right _ (mem_biUnion.mpr ⟨S,hs,hf S sub big A ha⟩))

end Erdos657.Lower.LocalSites
