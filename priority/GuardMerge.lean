import GuardMergeScale
import GuardMergeNet

/-!
# Merging a dense local cover into separated clusters

At each representative choose an empty annulus among the distances
to all other representatives. The variation in the guard radius is
controlled by its Lipschitz property, so that the annulus still
separates points of the retained population after a small enlargement.
-/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Lower
open scoped Classical

variable {K : Subfield ℝ} {U S T : Finset (Plane K)} {X Y : Plane K → ℂ}
  {H D i : ℕ} {B t : ℝ}

set_option maxHeartbeats 700000 in
theorem guard_merge_at (big : 3 ≤ B) (ht : 0 < t) (small : t ≤ mergeScale B i)
    (nt : T.Nonempty) (guards : Guards X Y U T H) (ss : S ⊆ U) (hu : U.Nonempty)
    (loss : D*(U \ S).card ≤ U.card)
    (positive : ∀ x ∈ S, 0 < reach X Y T x)
    (heavy : ∀ x ∈ S, U.card ≤ i*(localBall X Y U T t x).card) :
    ∃ A, Clusters X Y U S B H D i A := by
  obtain ⟨F,fs,cnt,cov⟩ := guard_centers hu heavy
  have cb : 1 ≤ 8*B := by linarith
  have bound := mergeScale_small big i
  have ts : 8*t ≤ 1 := by linarith only [small,bound.1]
  let m := reach X Y T
  have get (x : Plane K) := empty_annulus F cnt (fun z => gap X Y z x) cb
    (mul_nonneg ht.le (reach_pos X Y T x))
  choose a lo up clear using get
  let r (x : Plane K) := 4*(a x*(t*m x))
  let p (x : Plane K) := (x,r x)
  let A := F.image p
  have pieceA (q) (hq : q ∈ A) : piece X Y U H q := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    have pm : 0 < m x := positive x (fs hx)
    have pa : 0 < a x := lt_of_lt_of_le zero_lt_one (lo x)
    have l : 8*a x*t < 1 := by
      refine lt_of_le_of_lt ?_ bound.2
      exact mul_le_mul (mul_le_mul_of_nonneg_left (up x) (by norm_num)) small ht.le
        (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _))
    have rsmall : 2*r x < m x := by
      unfold r
      linarith only [mul_lt_mul_of_pos_right l pm]
    refine ⟨ss (fs hx),show 0 < r x by unfold r; positivity,guards x (ss (fs hx)) (r x) ?_⟩
    exact fun o ho => rsmall.trans_le (reach_le X Y x ho)
  have coverA (y : Plane K) (hy : y ∈ S) : ∃ q ∈ A, y ∈ inside X Y U q := by
    obtain ⟨x,hx,near⟩ := cov y hy
    refine ⟨p x,mem_image_of_mem _ hx,mem_filter.mpr ⟨ss hy,near.trans ?_⟩⟩
    change 2*(t*m x) ≤ r x
    have nn : 0 ≤ t*m x := mul_nonneg ht.le (reach_pos _ _ _ _)
    unfold r
    linarith only [mul_le_mul_of_nonneg_right (lo x) nn,nn]
  have ok : Clear X Y U S B A := by
    intro y hy q hq ring
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    obtain ⟨near,out⟩ := mem_sdiff.mp ring
    have near' : gap X Y y x ≤ B*r x := (mem_filter.mp near).2
    obtain ⟨z,hz,zy⟩ := cov y hy
    have tri : gap X Y z x ≤ gap X Y y x + 2*(t*m z) := by
      rw [gap_comm X Y y z] at zy
      exact (gap_triangle X Y z y x).trans
        ((add_le_add zy le_rfl).trans_eq (add_comm _ _))
    have tri' : gap X Y y x ≤ gap X Y z x + 2*(t*m z) :=
      (gap_triangle X Y y z x).trans ((add_le_add zy le_rfl).trans_eq (add_comm _ _))
    exact out (mem_filter.mpr ⟨ss hy,merge_bound big (reach_pos X Y T x) ht ts (lo x)
      (reach_lipschitz X Y nt z x) tri tri'
      ((norm_nonneg _).trans (le_max_left _ _)) (clear x z hz) near'⟩)
  obtain ⟨G,ga,pw,hit⟩ := disjoint_cover ok ss big pieceA coverA
  exact ⟨G,ss,loss.trans (by omega),(card_le_card ga).trans (card_image_le.trans cnt),
    fun q hq => pieceA q (ga hq),pw,hit,fun _ hy _ hq => outer_gap ok ss hy (ga hq)⟩

theorem guard_merge (H D i : ℕ) (big : 3 ≤ B) :
    ∃ t : ℝ, 0 < t ∧
    ∀ {K : Subfield ℝ} {U S T : Finset (Plane K)} {X Y : Plane K → ℂ},
    T.Nonempty → Guards X Y U T H → S ⊆ U → Function.Injective X → i < U.card →
    D*(U \ S).card ≤ U.card →
    (∀ x ∈ S, U.card ≤ i*(localBall X Y U T t x).card) →
    ∃ A, Clusters X Y U S B H D i A := by
  refine ⟨mergeScale B i,mergeScale_pos big i,?_⟩
  intro K U S T X Y nt guards ss inj large loss heavy
  exact guard_merge_at big (mergeScale_pos big i) le_rfl nt guards ss
    (card_pos.mp ((Nat.zero_le _).trans_lt large)) loss
    (fun x hx => heavy_reach inj large (heavy x hx)) heavy

#print axioms guard_merge_at
#print axioms guard_merge
end Erdos657.Geometry.Shells
