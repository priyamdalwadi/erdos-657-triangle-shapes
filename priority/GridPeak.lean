import GridSupport

/-!
# Recovering a graph from weighted comparisons

The weighted mass of any relation on the two sources is at most
the population of a graph with one neighborhood per cell, times n².
The second moment of the kernel also controls unweighted exceptions.
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues
open scoped Classical

variable {ι α : Type} {K : Subfield ℝ} {P : Finset (Plane K)} {S : Finset (Quad K)}

theorem source_bound (hp : Proper P) (hs : S ⊆ cycles P P)
    (u : Plane K → Plane K → ℝ) (nn : ∀ x y, 0 ≤ u x y) :
    (∑ p ∈ S, u p.1.1 p.1.2) ≤ P.card * (∑ x ∈ P, ∑ y ∈ P, u x y) := by
  have maps : Set.MapsTo Prod.fst (S : Set (Quad K)) ↑(P ×ˢ P) :=
    fun _ h => (mem_product.mp (mem_filter.mp (hs h)).1).1
  have h (e : PairSite K) : (S.filter fun p => p.1 = e).card ≤ P.card := by
    have b := cycles_source hp {e}
    simp only [mem_singleton,card_singleton,one_mul] at b
    exact (card_le_card (filter_subset_filter _ hs)).trans b
  rw [← sum_fiberwise_of_maps_to maps]
  have per (e : PairSite K) (_ : e ∈ P ×ˢ P) :
      (∑ p ∈ S.filter (fun p => p.1 = e), u p.1.1 p.1.2) ≤ P.card * u e.1 e.2 := by
    refine (sum_le_sum (g := fun _ => u e.1 e.2) fun p hp => ?_).trans ?_
    · rw [(mem_filter.mp hp).2]
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h e)) (nn _ _)
  refine (sum_le_sum per).trans_eq ?_
  rw [← mul_sum,sum_product]

theorem weight_square (P : Finset ι) (q : ι → α) :
    (∑ x ∈ P, ∑ y ∈ P, weight P q x y ^ 2) = (P.image q).card * (P.card : ℝ)^2 := by
  have same (x y : ι) : weight P q x y ^ 2 = weight P q x x * weight P q x y := by
    by_cases e : q x = q y
    · simp [weight,e,sq]
    simp [weight,e]
  simp only [same,← mul_sum]
  have e (x) (hx : x ∈ P) : weight P q x x * (∑ y ∈ P, weight P q x y) =
      weight P q x x * P.card := by rw [row_sum q hx]
  rw [sum_congr rfl e,← sum_mul,diagonal_sum,mul_assoc,sq]

def charge (P : Finset (Plane K)) (q : Plane K → α) (S : Finset (Quad K)) : ℝ :=
  ∑ p ∈ S, weight P q p.1.1 p.1.2

theorem charge_small (hp : Proper P) (hs : S ⊆ cycles P P) (q : Plane K → α)
    {ε : ℝ} (he : 0 ≤ ε) (size : (S.card : ℝ) * (P.image q).card ≤ ε^2 * (P.card : ℝ)^3) :
    charge P q S ≤ ε * (P.card : ℝ)^3 := by
  have bound := source_bound hp hs (fun x y => weight P q x y ^ 2) (fun _ _ => sq_nonneg _)
  rw [weight_square] at bound
  have c := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ))
    (fun p => weight P q p.1.1 p.1.2)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at c
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ _ := c.trans (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))
    _ = ((S.card : ℝ)*(P.image q).card) * (P.card : ℝ)^3 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right size
      (show 0 ≤ (P.card : ℝ)^3 by positivity)).trans_eq (by ring)

def patch (P : Finset ι) (q : ι → α) (A : ι → ι → Prop) (o : α → ι) :=
  P.filter fun y => A (o (q y)) y

theorem peak (P : Finset ι) [Nonempty ι] (q : ι → α) (A : ι → ι → Prop) :
    ∃ o : α → ι, (∀ a ∈ P.image q, o a ∈ cell P q a) ∧
      (∑ x ∈ P, ∑ y ∈ P, if A x y then weight P q x y else 0) ≤
        P.card * ((patch P q A o).card : ℝ) := by
  let u (x : ι) := ∑ y ∈ P, if A x y then weight P q x y else 0
  have e (a : α) (ha : a ∈ P.image q) : (cell P q a).Nonempty := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact ⟨x,mem_cell.mpr ⟨hx,rfl⟩⟩
  choose! o ho hm using fun a ha => exists_max_image (cell P q a) u (e a ha)
  refine ⟨o,ho,?_⟩
  have bound (x : ι) (hx : x ∈ P) :
      u x ≤ ∑ y ∈ P, if A (o (q y)) y then weight P q y x else 0 := by
    have h := mem_image_of_mem q hx
    refine (hm (q x) h x (mem_cell.mpr ⟨hx,rfl⟩)).trans_eq ?_
    refine sum_congr rfl fun y _ => ?_
    rw [weight_symm P q y x]
    have eo := (mem_cell.mp (ho _ h)).2
    by_cases he : q x = q y
    · rw [show weight P q (o (q x)) y = weight P q x y by simp only [weight,eo],he]
    · simp [weight,eo,he]
  refine (sum_le_sum bound).trans_eq ?_
  rw [sum_comm]
  have e' (y : ι) : (∑ x ∈ P, if A (o (q y)) y then weight P q y x else 0) =
      if A (o (q y)) y then (∑ x ∈ P, weight P q y x) else 0 := by
    by_cases h : A (o (q y)) y <;> simp [h]
  rw [sum_congr rfl (fun y _ => e' y),← sum_filter]
  change (∑ y ∈ patch P q A o, ∑ x ∈ P, weight P q y x) = _
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ h => row_sum q (mem_filter.mp h).1

theorem charge_peak (hp : Proper P) (hs : S ⊆ cycles P P) (q : Plane K → α)
    (A : Plane K → Plane K → Prop)
    (h : ∀ p ∈ S, q p.1.1 = q p.1.2 → A p.1.1 p.1.2) :
    ∃ o : α → Plane K, (∀ a ∈ P.image q, o a ∈ cell P q a) ∧
      charge P q S ≤ (P.card : ℝ)^2 * (patch P q A o).card := by
  obtain ⟨o,ho,b⟩ := peak P q A
  refine ⟨o,ho,?_⟩
  let u (x y : Plane K) := if A x y then weight P q x y else 0
  have v := source_bound hp hs u (by intro x y; unfold u; split <;>
    first | exact weight_nonneg _ _ _ _ | exact le_rfl)
  refine le_trans ?_ (v.trans ((mul_le_mul_of_nonneg_left b
    (Nat.cast_nonneg _)).trans_eq (by ring)))
  refine sum_le_sum fun p e => ?_
  by_cases he : q p.1.1 = q p.1.2
  · simp [u,h p e he]
  simp [u,weight,he]

end Erdos657.Geometry.Grid
