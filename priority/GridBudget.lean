import GridEnergy

/-!
# Weighted pairs on motion domains

Each ordered pair of distinct sources can be used by at most n
motions. For large domains the diagonal is charged to the other
points in the same domain.
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing
open scoped Classical

variable {ι γ α β Λ J : Type} {P : Finset ι} {G : Finset γ}
  {D : γ → Finset ι} {a : γ → ι → ι} {d : ι → ι → Λ} {k : ℝ}

def pairs (P : Finset ι) (q : ι → α) (S : Finset ι) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, off (weight P q) x y

theorem pairs_le (P : Finset ι) (q : ι → α) (S : Finset ι) :
    pairs P q S ≤ cost P q S := by
  rw [cost,diagonal_split]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => weight_nonneg _ _ _ _)

theorem pairs_upper (m : Motions P d G D a) (pin : ∀ x ∈ P, Set.InjOn (d x) P)
    (q : ι → α) :
    ∑ g ∈ G, pairs P q (D g) ≤ (P.card : ℝ)^3 := by
  refine (off_overlap m.source (fun x _ y _ => m.overlap pin x y)
    (weight P q) (fun _ _ _ _ => weight_nonneg _ _ _ _)).trans_eq ?_
  change (P.card : ℝ) * cost P q P = _
  rw [cost_full]
  ring

theorem diagonal_upper (m : Motions P d G D a) (pin : ∀ x ∈ P, Set.InjOn (d x) P)
    (hk : 0 < k) (big : ∀ g ∈ G, k + 1 ≤ ((D g).card : ℝ)) (q : ι → α) :
    ∑ g ∈ G, ∑ x ∈ D g, weight P q x x ≤
      (P.image q).card / k * (P.card : ℝ)^3 := by
  let F (x _ : ι) := weight P q x x
  have aux (g : γ) (hg : g ∈ G) :
      k * ∑ x ∈ D g, weight P q x x ≤
        ∑ x ∈ D g, ∑ y ∈ D g, off F x y := by
    have h := diagonal_split (D g) F
    change (∑ x ∈ D g, ∑ _y ∈ D g, weight P q x x) =
      (∑ x ∈ D g, weight P q x x) + _ at h
    simp only [sum_const,nsmul_eq_mul,← mul_sum] at h
    have nn : 0 ≤ ∑ x ∈ D g, weight P q x x :=
      sum_nonneg fun _ _ => weight_nonneg _ _ _ _
    linarith only [h,mul_le_mul_of_nonneg_right (big g hg) nn]
  apply le_of_mul_le_mul_left _ hk
  rw [mul_sum]
  refine (sum_le_sum aux).trans ((off_overlap m.source
    (fun x _ y _ => m.overlap pin x y) F (fun _ _ _ _ => weight_nonneg _ _ _ _)).trans_eq ?_)
  simp only [F,sum_const,nsmul_eq_mul,← mul_sum,diagonal_sum]
  field_simp

theorem budget (m : Motions P d G D a) (pin : ∀ x ∈ P, Set.InjOn (d x) P)
    (hk : 0 < k) (big : ∀ g ∈ G, k + 1 ≤ ((D g).card : ℝ)) (q : ι → α) :
    ∑ g ∈ G, cost P q (D g) ≤
      (1 + (P.image q).card / k) * (P.card : ℝ)^3 := by
  have e (g : γ) : cost P q (D g) =
      (∑ x ∈ D g, weight P q x x) + pairs P q (D g) :=
    diagonal_split _ _
  simp only [e,sum_add_distrib,add_mul,one_mul]
  rw [add_comm]
  exact add_le_add (pairs_upper m pin q) (diagonal_upper m pin hk big q)

theorem pairs_lower (m : Motions P d G D a) (pin : ∀ x ∈ P, Set.InjOn (d x) P)
    (hk : 0 < k) (big : ∀ g ∈ G, k + 1 ≤ ((D g).card : ℝ)) (q : ι → α) :
    ∑ g ∈ G, ((D g).card : ℝ)^2 ≤ (∑ g ∈ G, pairs P q (D g)) +
      (P.image q).card / k * (P.card : ℝ)^3 := by
  refine (sum_le_sum (s := G) fun g hg => cost_lower (m.source g hg) q).trans ?_
  have e (g : γ) : cost P q (D g) =
      (∑ x ∈ D g, weight P q x x) + pairs P q (D g) :=
    diagonal_split _ _
  simp only [e,sum_add_distrib]
  rw [add_comm]
  exact add_le_add le_rfl (diagonal_upper m pin hk big q)

/-- Contributions of pairwise disjoint sets of motions can be charged
to one terminal partition refining all partitions used in the sum. -/
theorem band_sum (m : Motions P d G D a) (pin : ∀ x ∈ P, Set.InjOn (d x) P)
    (hk : 0 < k) (big : ∀ g ∈ G, k + 1 ≤ ((D g).card : ℝ))
    {I : Finset J} {B : J → Finset γ} (sub : ∀ i ∈ I, B i ⊆ G)
    (sep : Set.PairwiseDisjoint (I : Set J) B) {q : J → ι → α} {r : ι → β}
    (refine_all : ∀ i ∈ I, Refines P (q i) r) :
    ∑ i ∈ I, ∑ g ∈ B i, cost P (q i) (D g) ≤
      (1 + (P.image r).card / k) * (P.card : ℝ)^3 := by
  have cover : I.biUnion B ⊆ G := by
    intro g hg
    obtain ⟨i,hi,hg⟩ := mem_biUnion.mp hg
    exact sub i hi hg
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg cover
    (fun g _ _ => cost_nonneg P r (D g))).trans (budget m pin hk big r))
  rw [sum_biUnion sep]
  exact sum_le_sum fun i hi => sum_le_sum fun g hg =>
    cost_mono (m.source g (sub i hi hg)) (refine_all i hi)

theorem band_small (m : Motions P d G D a) (pin : ∀ x ∈ P, Set.InjOn (d x) P)
    (hk : 0 < k) (big : ∀ g ∈ G, k + 1 ≤ ((D g).card : ℝ))
    {I : Finset J} (hi : I.Nonempty) {B : J → Finset γ}
    (sub : ∀ i ∈ I, B i ⊆ G) (sep : Set.PairwiseDisjoint (I : Set J) B)
    {q : J → ι → α} {r : ι → β} (refine_all : ∀ i ∈ I, Refines P (q i) r) :
    ∃ i ∈ I, I.card * (∑ g ∈ B i, cost P (q i) (D g)) ≤
      (1 + (P.image r).card / k) * (P.card : ℝ)^3 := by
  obtain ⟨j,hj,hmin⟩ := exists_min_image I
    (fun i => ∑ g ∈ B i, cost P (q i) (D g)) hi
  refine ⟨j,hj,?_⟩
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum hmin).trans (band_sum m pin hk big sub sep refine_all)

end Erdos657.Geometry.Grid
