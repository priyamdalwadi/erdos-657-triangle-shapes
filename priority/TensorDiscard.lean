import PairReject

/-!
# Discarding comparisons with large tensor discrepancy

Charge a discarded comparison to an expensive source or target edge.
Once one such edge and the first site of the opposite edge are fixed,
properness fixes its other site. The index map may identify sites.
-/

noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {ι J : Type} {K : Subfield ℝ} {P : Finset (Plane K)}
  {E : Finset (PairSite K)}

def mismatches (U : Finset ι) (a : ι → Plane K) (I : Finset J) (u v : J → ι → ℂ)
    (c : ℝ) (E : Finset (PairSite K)) :=
  (couples E).filter fun p =>
    ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, ∃ w ∈ U,
      (a x,a z) = leftPair p ∧ (a y,a w) = rightPair p ∧
      c * I.card < discrepancy I u v x y z w

theorem cycles_source (hp : Proper P) (M : Finset (PairSite K)) :
    ((cycles P P).filter fun p => p.1 ∈ M).card ≤ M.card * P.card := by
  rw [← card_product]
  apply card_le_card_of_injOn fun p => (p.1,p.2.1)
  · intro p h
    obtain ⟨h,hm⟩ := mem_filter.mp h
    exact mem_product.mpr ⟨hm,(mem_product.mp (mem_product.mp (mem_filter.mp h).1).2).1⟩
  intro p h q k e
  have h₁ := congrArg Prod.fst e
  change p.1 = q.1 at h₁
  have h₂ : p.2.1 = q.2.1 := congrArg Prod.snd e
  obtain ⟨hp',hl⟩ := mem_filter.mp (mem_filter.mp h).1
  obtain ⟨hq',hl'⟩ := mem_filter.mp (mem_filter.mp k).1
  obtain ⟨hw,hz⟩ := mem_product.mp (mem_product.mp hp').2
  have hz' := (mem_product.mp (mem_product.mp hq').2).2
  refine Prod.ext h₁ (Prod.ext h₂ (proper_label hp _ hw hz hz' ?_))
  rw [h₁] at hl
  have hlen : lengthLabel p.2.1 p.2.2 = lengthLabel q.2.1 q.2.2 := hl.symm.trans hl'
  rwa [← h₂] at hlen

theorem cycles_edges (hp : Proper P) (M : Finset (PairSite K)) :
    ((cycles P P).filter fun p => p.1 ∈ M ∨ p.2.swap ∈ M).card ≤ 2 * M.card * P.card := by
  rw [filter_or,two_mul,add_mul]
  refine (card_union_le _ _).trans (Nat.add_le_add (cycles_source hp M) ?_)
  refine le_trans ?_ ((cycles_source hp (M.image Prod.swap)).trans
    (Nat.mul_le_mul_right _ card_image_le))
  apply card_le_card_of_injOn Prod.swap
  · intro p h
    obtain ⟨h,hm⟩ := mem_filter.mp h
    obtain ⟨h,hl⟩ := mem_filter.mp h
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h₂,h₁⟩,hl.symm⟩,
      mem_image.mpr ⟨p.2.swap,hm,rfl⟩⟩
  exact fun _ _ _ _ e => congrArg Prod.swap e

variable {U : Finset ι} {a : ι → Plane K} {I : Finset J} {u v : J → ι → ℂ}
  {c B : ℝ} {W : ι → ι → ℝ}

theorem mismatches_le (hp : Proper P) (sub : E ⊆ P ×ˢ P) (hc : 0 < c)
    (h₀ : ∀ x ∈ U, ∀ y ∈ U, 0 ≤ W x y)
    (hb : (∑ x ∈ U, ∑ y ∈ U, W x y) ≤ B)
    (hcost : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ w ∈ U,
      len (a x,a y) = len (a w,a z) →
      discrepancy I u v x y z w ≤ W x y + W z w) :
    c * I.card * (mismatches U a I u v c E).card ≤ 4 * B * P.card := by
  let Z := (U ×ˢ U).filter fun t => c * I.card / 2 ≤ W t.1 t.2
  let M := Z.image (Prod.map a a)
  have hz : c * I.card / 2 * Z.card ≤ B := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    rw [← sum_product'] at hb
    refine (sum_le_sum (fun p (h : p ∈ Z) => (mem_filter.mp h).2)).trans
      (le_trans ?_ hb)
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
    intro p h _
    exact h₀ p.1 (mem_product.mp h).1 p.2 (mem_product.mp h).2
  have cover : mismatches U a I u v c E ⊆
      (cycles P P).filter fun p => p.1 ∈ M ∨ p.2.swap ∈ M := by
    intro p h
    obtain ⟨h,x,hx,y,hy,z,hz,w,hw,l,r,bad⟩ := mem_filter.mp h
    obtain ⟨lx,lz⟩ := Prod.mk.inj l
    obtain ⟨ry,rw⟩ := Prod.mk.inj r
    have e : (a x,a y) = p.1 := Prod.ext lx ry
    have f : (a w,a z) = p.2 := Prod.ext rw lz
    have eq : len (a x,a y) = len (a w,a z) := by
      rw [e,f]
      exact (mem_filter.mp h).2
    have high := bad.trans_le (hcost x hx y hy z hz w hw eq)
    refine mem_filter.mpr ⟨couples_sub sub h,?_⟩
    by_cases k : c * I.card / 2 ≤ W x y
    · exact Or.inl (mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,k⟩,e⟩)
    have k' : c * I.card / 2 ≤ W z w := by linarith only [high,k]
    exact Or.inr (mem_image.mpr ⟨(z,w),mem_filter.mpr ⟨mem_product.mpr ⟨hz,hw⟩,k'⟩,
      congrArg Prod.swap f⟩)
  have n : (mismatches U a I u v c E).card ≤ 2 * Z.card * P.card :=
    (card_le_card cover).trans ((cycles_edges hp M).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ card_image_le)))
  have n' : ((mismatches U a I u v c E).card : ℝ) ≤ 2 * Z.card * P.card := by
    exact_mod_cast n
  refine (mul_le_mul_of_nonneg_left n' (by positivity : 0 ≤ c * I.card)).trans ?_
  calc
    _ = 4 * (c * I.card / 2 * Z.card) * P.card := by ring
    _ ≤ 4 * B * P.card := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hz (by norm_num)) (Nat.cast_nonneg _)

#print axioms mismatches_le

end Erdos657.Geometry
