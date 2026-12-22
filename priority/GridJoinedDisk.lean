import GridJoinedFamily

/-!
# Extracting a graph with a uniform modulus at one scale

Cover a disk of triple radius by boundedly many smaller disks.
The best small disk has enough points sharing a single label to
pay for discarding the other points of the larger disk.
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {X : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {g : Turn K} {p : Quad K}
  {M C H J D : ℕ} {r d δ B η ε : ℝ}



variable {R : ℕ} {S : Finset (Plane K)} {q : Plane K → Plane K} {x : Plane K}

theorem triple_disk (pack : PackingLimit 1 R) (hr : 0 < r)
    (best : ∀ y ∈ S, (popBall S X y r).card ≤ (popBall S X x r).card) :
    (popBall S X x (3*r)).card ≤ R * (popBall S X x r).card := by
  let T := popBall S X x (3*r)
  let V y := popBall S X y (r/2)
  have self (y) (hy : y ∈ T) : y ∈ V y :=
    mem_filter.mpr ⟨(mem_filter.mp hy).1,by rw [sub_self,norm_zero]; positivity⟩
  obtain ⟨D,sub,dis,cov⟩ := greedy_disks T (fun _ => 0) V (fun y hy => ⟨y,self _ hy⟩)
  have small : D.card ≤ R := by
    apply pack K D X (r/2) (by positivity)
    · intro y hy z hz
      have a := (mem_filter.mp (sub hy)).2
      have b := (mem_filter.mp (sub hz)).2
      rw [norm_sub_rev] at a
      linarith only [a,b,hr,norm_sub_le_norm_sub_add_norm_sub (X z) (X x) (X y)]
    intro y hy z hz ne
    rw [one_mul]
    exact le_of_not_ge fun h => disjoint_left.mp (dis hy hz ne)
      (mem_filter.mpr ⟨(mem_filter.mp (sub hz)).1,h⟩) (self z (sub hz))
  let W y := popBall S X y r
  have all : T ⊆ D.biUnion W := by
    intro y hy
    obtain ⟨z,hz,_,w,hw,hw'⟩ := cov y hy
    have a := (mem_filter.mp hw).2
    have b := (mem_filter.mp hw').2
    rw [norm_sub_rev] at b
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨(mem_filter.mp hy).1,
      (norm_sub_le_norm_sub_add_norm_sub _ (X w) _).trans
        ((add_le_add b a).trans_eq (add_halves r))⟩⟩
  refine ((card_le_card all).trans card_biUnion_le).trans ?_
  have f (y) (hy : y ∈ D) : (W y).card ≤ (W x).card := best y (mem_filter.mp (sub hy)).1
  exact (sum_le_sum f).trans (by simpa using Nat.mul_le_mul_right (W x).card small)

theorem choose_label (sub : S ⊆ P) (st : Stable P X q r R) (hx : x ∈ S) (hr : 0 < r) :
    ∃ U ⊆ popBall S X x r, (popBall S X x r).card ≤ R*U.card ∧
      ∀ y ∈ U, ∀ z ∈ U, q y = q z := by
  let T := popBall S X x r
  let F (a) := T.filter fun y => q y = a
  have small : (T.image q).card ≤ R :=
    (card_le_card (image_mono q (filter_subset_filter _ sub))).trans (st _ (sub hx))
  have hit : x ∈ T := mem_filter.mpr ⟨hx,by simpa using hr.le⟩
  obtain ⟨a,_,best⟩ := exists_max_image (T.image q) (fun a => (F a).card)
    ⟨q x,mem_image_of_mem _ hit⟩
  refine ⟨F a,filter_subset _ _,?_,fun y hy z hz =>
    (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm⟩
  have maps : Set.MapsTo q T (T.image q) := fun y hy => mem_image_of_mem _ hy
  change T.card ≤ _
  rw [card_eq_sum_card_fiberwise maps]
  exact (sum_le_sum best).trans (by simpa using Nat.mul_le_mul_right (F a).card small)

#print axioms triple_disk
#print axioms choose_label
end Erdos657.Geometry.Grid
