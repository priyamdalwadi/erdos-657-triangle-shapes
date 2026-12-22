import RichPlane

/-!
# A single exceptional set for all small match sets

Deleting every motion with a discarded match and another distinct
source makes the two surviving matches available simultaneously.
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Nr Nr.Sw Nr.Sw.Mt Nr.Dv Nr.DG Nr.Cr Nr.Cr.Tr
open Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {C m : ℕ}
  {A B : Finset (Plane K × Plane K)} {D : Finset ℝ}

private def keep (P : Finset (Plane K)) (m : ℕ) (A B : Finset (Plane K × Plane K)) :=
  (A.image (fun p => (embed p.1,embed p.2)) ∪ B.image (fun p => (embed p.2,embed p.1))) \
    omitted (pop P) m

theorem paired_bound (data : Dt (pop P) D P.card C)
    (hr : RB (pop P) m) (ht : Th (pop P) m) (hm : 3 ≤ m)
    (hu : U ⊆ P) (hv : V ⊆ P) (hne : ∀ x ∈ U, ∀ y ∈ V, x ≠ y)
    (ha : A ⊆ U ×ˢ V) (hb : B ⊆ U ×ˢ V) (hs : A.card+B.card ≤ (2*m)^2) :
    (pairedHits U V (lost P m) A B).card ≤ 2*1016868*(A.card+B.card)*(2*m) := by
  let L := keep P m A B
  have hl : L.card ≤ A.card+B.card :=
    (card_le_card sdiff_subset).trans
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have sub : L ⊆ pop P ×ˢ pop P := by
    intro z hz
    rcases mem_union.mp (mem_sdiff.mp hz).1 with h|h
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      obtain ⟨hx,hy⟩ := mem_product.mp (ha hp)
      exact mem_product.mpr ⟨mem_image_of_mem _ (hu hx),mem_image_of_mem _ (hv hy)⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp (hb hp)
    exact mem_product.mpr ⟨mem_image_of_mem _ (hv hy),mem_image_of_mem _ (hu hx)⟩
  let F := pairedHits U V (lost P m) A B
  have unit : ∀ g ∈ F.image motion, UN g := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
    exact turn_norm hne (mem_sdiff.mp (mem_filter.mp hg).1).1
  have rich : ∀ g ∈ F.image motion, 2 ≤ (Sl.Ht id L g).card := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
    obtain ⟨hg,⟨p,hp,h₁⟩,q,hq,h₂⟩ := mem_filter.mp hg
    obtain ⟨hg,good⟩ := mem_sdiff.mp hg
    obtain ⟨hx,hz⟩ := mem_product.mp (ha hp)
    obtain ⟨hw,hy⟩ := mem_product.mp (hb hq)
    have ne := hne _ hx _ hy
    have hg' := turns_mono hu hv hg
    have u : UN (motion g) := turn_norm hne hg
    have a : (embed p.1,embed p.2) ∈ L := by
      refine mem_sdiff.mpr ⟨mem_union_left _ (mem_image.mpr ⟨p,hp,rfl⟩),fun h => ?_⟩
      exact good (mem_filter.mpr ⟨hg',u,_,hu hx,_,hv hz,h,h₁,_,hv hy,ne,_,hu hw,h₂⟩)
    have b : (embed q.2,embed q.1) ∈ L := by
      refine mem_sdiff.mpr ⟨mem_union_right _ (mem_image.mpr ⟨q,hq,rfl⟩),fun h => ?_⟩
      exact good (mem_filter.mpr ⟨hg',u,_,hv hy,_,hu hw,h,h₂,_,hu hx,ne.symm,_,hv hz,h₁⟩)
    exact one_lt_card.mpr ⟨_,mem_filter.mpr ⟨a,at_image h₁⟩,
      _,mem_filter.mpr ⟨b,at_image h₂⟩,fun e => ne (embed_injective (congrArg Prod.fst e))⟩
  have count := two_rich data hr ht hm sub (fun _ hz => (mem_sdiff.mp hz).2)
    (hl.trans hs) unit rich
  rw [card_image_of_injective _ motion_injective] at count
  exact count.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl))


private theorem scale {n k : ℕ} (hk : 0 < k) (hn : 3*k ≤ n) :
    ∃ m : ℕ, 3 ≤ m ∧ n ≤ k*m ∧ k*m ≤ 2*n := by
  have h := (Nat.le_div_iff_mul_le hk).mpr hn
  have h' := Nat.mod_add_div n k
  have h'' := Nat.mod_lt n hk
  exact ⟨n / k + 1,by omega, by rw [mul_add,mul_one]; omega,
    by rw [mul_add,mul_one]; omega⟩

theorem small_incidence : SmallIncidence := by
  intro C W
  let k := 8*1016868*(W+1)
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨n₀,hclean⟩ := Filter.eventually_atTop.1 (eventual_clean (C+1) W k hk)
  refine ⟨k^2,max n₀ (3*k),?_⟩
  intro K P hn hp hd
  obtain ⟨hn₀,hk'⟩ := max_le_iff.mp hn
  obtain ⟨D,data⟩ := pop_data hp hd (by omega)
  obtain ⟨m,hm,hl,hh⟩ := scale hk hk'
  obtain ⟨hr,ht,he⟩ := hclean P.card hn₀ _ _ data m hl
  refine ⟨lost P m,?_,?_⟩
  · calc
      _ ≤ W * ((omitted (pop P) m).card * P.card) := Nat.mul_le_mul_left _ (lost_count hp m)
      _ ≤ P.card^2 * P.card := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ he
      _ = _ := by ring
  intro U hu V hv ne A ha B hb hs
  have hsize : A.card+B.card ≤ (2*m)^2 := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hk 2)
    refine hs.trans ((Nat.pow_le_pow_left hl 2).trans ?_)
    rw [mul_pow k]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have h := paired_bound data hr ht hm hu hv ne ha hb hsize
  have hw : 8*1016868*W ≤ k := by unfold k; omega
  have hw' : 4*1016868*W*m ≤ P.card := by
    have := (Nat.mul_le_mul_right m hw).trans hh
    linarith only [this]
  calc
    _ ≤ W * (2*1016868*(A.card+B.card)*(2*m)) := Nat.mul_le_mul_left _ h
    _ = 4*1016868*W*m*(A.card+B.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hw'

#print axioms small_incidence

end Erdos657.Geometry
