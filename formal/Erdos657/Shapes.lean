import Erdos657.Heron
import Erdos657.Counting

/-!
From the uniform square-value hypothesis to the oriented shape count.
All distances in this file are squared. The point configurations are
arbitrary finite subsets of an ordered field squared.
-/

namespace Erdos657.Shapes
open Finset Erdos657.Heron Erdos657.Counting

section Aggregation

/-- Aggregate the excess over all first sides. -/
theorem aggregate {α : Type*} (S : Finset α) (m : α → ℕ) (B : ℕ)
    (h : ∀ a ∈ S, (m a - 6 * S.card)^3 ≤ B * S.card^5) :
    ((∑ a ∈ S, m a) - 6*S.card^2)^3 ≤ B * S.card^8 := by
  have h₀ : (∑ a ∈ S, m a) ≤ 6 * S.card^2 + ∑ a ∈ S, (m a - 6*S.card) := by
    calc
      _ ≤ ∑ a ∈ S, (6*S.card + (m a - 6*S.card)) := sum_le_sum (by intros; omega)
      _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id]; ring
  calc
    _ ≤ (∑ a ∈ S, (m a - 6*S.card))^3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ _ := cube_sum S _
    _ ≤ S.card^2 * (∑ _a ∈ S, B * S.card^5) := Nat.mul_le_mul_left _ (sum_le_sum h)
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]; ring

end Aggregation

section Field

variable {K : Type*} [Field K] [CharZero K]

open scoped Classical in
noncomputable def neighbors (S : Finset K) (a c : K) : Finset K :=
  S.filter fun b => IsSquare (F a b c)

open scoped Classical in
noncomputable def admissible (S : Finset K) : Finset (K × K × K) :=
  (S ×ˢ (S ×ˢ S)).filter fun t => IsSquare (F t.1 t.2.1 t.2.2)

theorem slice_bound {B : ℕ} (hU : UniformSquares K B) {S : Finset K}
    (hS : ∀ x ∈ S, x ≠ 0) {a : K} (ha : a ∈ S) :
    ((∑ c ∈ S, (neighbors S a c).card) - 6*S.card)^3 ≤ B * S.card^5 := by
  classical
  refine degree_excess S (neighbors S a) (forbidden S a) B (fun c _ => ?_)
    (fun b _ => card_forbidden S a b) ?_
  · exact filter_subset _ _
  intro b hb d hd e he hbd hbe hde
  apply common_bound hS ha hb hd he hbd hbe hde hU
  intro c hc
  obtain ⟨_, h₁, h₂, h₃⟩ := mem_filter.mp hc
  exact ⟨(mem_filter.mp h₁).2,(mem_filter.mp h₂).2,(mem_filter.mp h₃).2⟩

omit [CharZero K] in
theorem admissible_card (S : Finset K) :
    (admissible S).card = ∑ a ∈ S, ∑ c ∈ S, (neighbors S a c).card := by
  classical
  unfold admissible
  have hcard (s : Finset (K × K × K)) (p : K × K × K → Prop) [DecidablePred p] :
      (s.filter p).card = ∑ t ∈ s, if p t then 1 else 0 := by simp
  rw [hcard, sum_product]
  apply sum_congr rfl
  intro a _
  rw [sum_product, sum_comm]
  simp only [sum_boole, Nat.cast_id, neighbors]

/-- The excess over the quadratic term has cube at most B times q^8. -/
theorem admissible_bound {B : ℕ} (hU : UniformSquares K B) {S : Finset K}
    (hS : ∀ x ∈ S, x ≠ 0) :
    ((admissible S).card - 6*S.card^2)^3 ≤ B * S.card^8 := by
  rw [admissible_card]
  exact aggregate S _ B fun _ ha => slice_bound hU hS ha

end Field

section Geometry

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The set of squared positive distances. -/
def distances (P : Finset (K × K)) : Finset K :=
  ((P ×ˢ P).image fun z => sq (z.1 - z.2)).erase 0

/-- All ordered triples of pairwise distinct points, including collinear ones. -/
def triples (P : Finset (K × K)) :=
  (P ×ˢ (P ×ˢ P)).filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

def shapes (P : Finset (K × K)) :=
  (triples P).image fun t => shape (t.2.1 - t.1) (t.2.2 - t.1)

private theorem mem_distances {P : Finset (K × K)} {u v : K × K}
    (hu : u ∈ P) (hv : v ∈ P) (hne : u ≠ v) : sq (u-v) ∈ distances P := by
  refine mem_erase.mpr ⟨?_, mem_image.mpr ⟨(u,v), mem_product.mpr ⟨hu,hv⟩, rfl⟩⟩
  intro h
  have h₁ := sq_nonneg (u-v).1
  have h₂ := sq_nonneg (u-v).2
  unfold Heron.sq at h
  have hx : (u-v).1 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hy : (u-v).2 = 0 := sq_eq_zero_iff.mp (by linarith)
  exact hne (sub_eq_zero.mp (Prod.ext hx hy))

theorem shape_card_le (P : Finset (K × K)) :
    (shapes P).card ≤ 2 * (admissible (distances P)).card := by
  classical
  let D := distances P
  let R := admissible D ×ˢ (univ : Finset Bool)
  let g : (K × K × K) × Bool → K × K × K × Bool :=
    fun s => (s.1.1,s.1.2.1,s.1.2.2,s.2)
  have hsub : shapes P ⊆ R.image g := by
    intro t ht
    obtain ⟨⟨x,y,z⟩, hm, rfl⟩ := mem_image.mp ht
    simp only [triples, mem_filter, mem_product] at hm
    obtain ⟨⟨hx,hy,hz⟩, hxy,hxz,hyz⟩ := hm
    refine mem_image.mpr ⟨((sq (y-x), sq (z-x), sq ((y-x)-(z-x))),
      decide (0 ≤ det (y-x) (z-x))), mem_product.mpr ⟨?_, mem_univ _⟩, rfl⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_distances hy hx hxy.symm,
      mem_product.mpr ⟨mem_distances hz hx hxz.symm, ?_⟩⟩, isSquare_of_vectors _ _⟩
    simpa only [sub_sub_sub_cancel_right] using mem_distances hy hz hyz
  calc
    _ ≤ (R.image g).card := card_le_card hsub
    _ ≤ R.card := card_image_le
    _ = _ := by simp [R, D, mul_comm]

/-- Main finite upper bound. It needs uniformity for squarefree sextics
over the single common field K. No assumption on repeated distances is used. -/
theorem oriented_bound {B : ℕ} (hU : UniformSquares K B) (P : Finset (K × K)) :
    ((shapes P).card - 12 * (distances P).card^2)^3 ≤ 8 * B * (distances P).card^8 := by
  have hS : ∀ x ∈ distances P, x ≠ 0 := fun x hx => (mem_erase.mp hx).1
  have h := shape_card_le P
  calc
    _ ≤ (2 * ((admissible (distances P)).card - 6*(distances P).card^2))^3 :=
      Nat.pow_le_pow_left (by omega) _
    _ = 8 * ((admissible (distances P)).card - 6*(distances P).card^2)^3 := by
        rw [mul_pow]; rfl
    _ ≤ 8 * (B * (distances P).card^8) := Nat.mul_le_mul_left _ (admissible_bound hU hS)
    _ = _ := by ring

end Geometry
end Erdos657.Shapes
