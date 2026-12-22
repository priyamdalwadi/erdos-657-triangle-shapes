import ShellLocal
import ShellPartition

/-!
# A bounded net at the local guard radius

Greedy selection uses decreasing radii. The disjoint witnesses live
in the whole population even when only the centers in S are eligible.
-/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Lower
open scoped Classical

variable {K : Subfield ℝ} {U S T : Finset (Plane K)} {X Y : Plane K → ℂ}
  {x y : Plane K} {i : ℕ} {t : ℝ}

theorem reach_lipschitz (X Y : Plane K → ℂ) (nt : T.Nonempty) (x y : Plane K) :
    reach X Y T x ≤ reach X Y T y + gap X Y x y := by
  apply sub_le_iff_le_add.mp
  refine le_reach nt ?_
  intro z hz
  exact sub_le_iff_le_add.mpr ((reach_le X Y x hz).trans
    ((gap_triangle X Y x y z).trans_eq (add_comm _ _)))

theorem heavy_reach (inj : Function.Injective X) (large : i < U.card)
    (mass : U.card ≤ i * (localBall X Y U T t x).card) : 0 < reach X Y T x := by
  by_contra! bad
  have eq := le_antisymm bad (reach_pos _ _ _ _)
  have sub : localBall X Y U T t x ⊆ {x} := by
    intro y hy
    have h : gap X Y y x ≤ t * reach X Y T x := (mem_filter.mp hy).2
    rw [eq,mul_zero] at h
    have le : ‖X y-X x‖ ≤ 0 := (le_max_left _ _).trans h
    exact mem_singleton.mpr (inj (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm le (norm_nonneg _)))))
  have bound := mass.trans (Nat.mul_le_mul_left i (card_le_card sub))
  rw [card_singleton,mul_one] at bound
  exact large.not_ge bound

theorem guard_centers (hu : U.Nonempty)
    (heavy : ∀ x ∈ S, U.card ≤ i*(localBall X Y U T t x).card) :
    ∃ A ⊆ S, A.card ≤ i ∧ ∀ y ∈ S, ∃ x ∈ A, gap X Y y x ≤ 2*(t*reach X Y T x) := by
  let L := localBall X Y U T t
  have n := card_pos.mpr hu
  have ne (x : Plane K) (hx : x ∈ S) : (L x).Nonempty :=
    card_pos.mp (Nat.pos_of_mul_pos_left (n.trans_le (heavy x hx)))
  obtain ⟨A,sub,dis,cov⟩ := Grid.greedy_disks S (fun x => -(t*reach X Y T x)) L ne
  refine ⟨A,sub,?_,?_⟩
  · have s : A.biUnion L ⊆ U := biUnion_subset.mpr (fun _ _ => ball_subset)
    apply Nat.le_of_mul_le_mul_right _ n
    calc
      A.card * U.card = ∑ _ ∈ A, U.card := by simp
      _ ≤ ∑ x ∈ A, i*(L x).card := sum_le_sum fun x hx => heavy x (sub hx)
      _ = i*(A.biUnion L).card := by rw [← mul_sum,card_biUnion dis]
      _ ≤ i*U.card := Nat.mul_le_mul_left _ (card_le_card s)
  intro y hy
  obtain ⟨x,hx,e,z,hz,hz'⟩ := cov y hy
  have zx : gap X Y z x ≤ t*reach X Y T x := (mem_filter.mp hz).2
  have zy : gap X Y z y ≤ t*reach X Y T y := (mem_filter.mp hz').2
  rw [gap_comm] at zy
  exact ⟨x,hx,(gap_triangle X Y y z x).trans
    ((add_le_add (zy.trans (neg_le_neg_iff.mp e)) zx).trans_eq (two_mul _).symm)⟩

#print axioms guard_centers
end Erdos657.Geometry.Shells
