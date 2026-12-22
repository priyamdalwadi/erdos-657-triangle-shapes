import ZoomTreeTail

/-!
# Compatible cuts at unrelated scales

A radius is attached to each anchor. The addresses of a point record
whether it lies to the left, inside or to the right of each anchor
interval at each preceding stage. Thus empty gaps also have addresses
and every cut refines its predecessor on the entire population.
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset Erdos657.Packing Erdos657.Geometry.Grid
open scoped Classical

variable {ι : Type} {P D : Finset ι} {W : ι → ℝ} {R : ℕ → ι → ℝ} {L i j : ℕ}
  {x y z : ι} {ε : ℝ}

def band (P : Finset ι) (W : ι → ℝ) (r : ℝ) (x : ι) :=
  P.filter fun y => |W y-W x| ≤ r

structure Frame (P D : Finset ι) (W : ι → ℝ) (R : ℕ → ι → ℝ) (L : ℕ) : Prop where
  sub : D ⊆ P
  pos : ∀ i ≤ L, ∀ x ∈ D, 0 < R i x
  anti : ∀ i ≤ L, ∀ j ≤ i, ∀ x ∈ D, R i x ≤ R j x
  same : ∀ i ≤ L, ∀ x ∈ D, ∀ y ∈ D, |W y-W x| ≤ R i x → R i y = R i x
  gap : ∀ i ≤ L, ∀ x ∈ D, ∀ y ∈ P,
    4*|W y-W x| ≤ R i x ∨ 4*R i x ≤ |W y-W x|

structure Cuts (P : Finset ι) (W : ι → ℝ) (R : ℕ → ι → ℝ) (L : ℕ) (ε : ℝ) : Prop where
  pos : ∀ i ≤ L, ∀ x ∈ P, 0 < R i x
  anti : ∀ i ≤ L, ∀ j ≤ i, ∀ x ∈ P, R i x ≤ R j x
  same : ∀ i ≤ L, ∀ x ∈ P, ∀ y ∈ P, |W y-W x| ≤ R i x → R i y = R i x
  gap : ∀ i ≤ L, ∀ z ∈ P, ∀ x ∈ P, ∀ y ∈ P,
    4*|W y-W x| ≤ R i z ∨ 4*R i z ≤ |W y-W x|
  drop : ∀ i < L, ∀ x ∈ P, ((band P W (R (i+1) x) x).card:ℝ) ≤
    ε/2 * (band P W (R i x) x).card

theorem Cuts.frame (c : Cuts P W R L ε) : Frame P P W R L :=
  ⟨Subset.refl _,c.pos,c.anti,c.same,fun i hi x hx y hy => c.gap i hi x hx x hx y hy⟩

def side (c r t : ℝ) : ℝ := if c+r < t then 1 else if t < c-r then -1 else 0

theorem side_zero {c r t : ℝ} : side c r t = 0 ↔ |t-c| ≤ r := by
  rw [abs_le]
  unfold side
  split_ifs <;> constructor <;> intro h <;> first | linarith | constructor <;> linarith

theorem side_mono {c r t u : ℝ} (htu : t ≤ u) : side c r t ≤ side c r u := by
  unfold side
  split_ifs <;> linarith

private theorem side_stable {c x y r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (near : 4*|y-x| ≤ r)
    (same : 4*|x-c| ≤ s ∧ r = s ∨ 4*s ≤ |x-c| ∧ 4*r ≤ |x-c|) :
    side c s y = side c s x := by
  have l := le_abs_self (y-x)
  have u := neg_le_abs (y-x)
  rcases same with ⟨h,e⟩|⟨h,e⟩
  · have v := le_abs_self (x-c)
    have w := neg_le_abs (x-c)
    rw [side_zero.mpr (show |y-c| ≤ s by rw [abs_le]; constructor <;> linarith),
      side_zero.mpr (show |x-c| ≤ s by linarith)]
  rcases le_total x c with a|a
  · rw [abs_of_nonpos (sub_nonpos.mpr a)] at h e
    unfold side
    split_ifs <;> linarith
  rw [abs_of_nonneg (sub_nonneg.mpr a)] at h e
  unfold side
  split_ifs <;> linarith

def address (D : Finset ι) (W : ι → ℝ) (R : ℕ → ι → ℝ) (i : ℕ) (x : ι) :=
  fun j z => if j ≤ i ∧ z ∈ D then side (W z) (R j z) (W x) else 0

def indexAt (D : Finset ι) (W : ι → ℝ) (R : ℕ → ι → ℝ) (i : ℕ) (x : ι) :=
  ∑ z ∈ D, side (W z) (R i z) (W x)

theorem address_step (P D : Finset ι) (W : ι → ℝ) (R : ℕ → ι → ℝ) (i : ℕ) :
    Ordered P (address D W R i) (address D W R (i+1)) (indexAt D W R (i+1)) := by
  constructor
  · intro x _ y _ e
    funext j z
    have h := congrFun (congrFun e j) z
    by_cases a : j ≤ i ∧ z ∈ D
    · have b : j ≤ i+1 ∧ z ∈ D := ⟨le_trans a.1 (Nat.le_succ _),a.2⟩
      simpa only [address,a,b,ite_true] using h
    simp only [address,a,ite_false]
  intro x _ y _ e
  refine sum_congr rfl fun z hz => ?_
  simpa [address,hz] using congrFun (congrFun e (i+1)) z

theorem Frame.tiny (c : Frame P D W R L) (hi : i ≤ L)
    (hx : x ∈ D) (hy : y ∈ P) (h : |W y-W x| ≤ R i x) :
    4 * |W y-W x| ≤ R i x := by
  rcases c.gap i hi x hx y hy with e|e
  · exact e
  linarith only [c.pos i hi x hx,h,e]

theorem Frame.tag (c : Frame P D W R L) (hi : i ≤ L)
    (hx : x ∈ D) (hy : y ∈ P) :
    address D W R i y = address D W R i x ↔ |W y-W x| ≤ R i x := by
  constructor
  · intro e
    have h := congrFun (congrFun e i) x
    have z : side (W x) (R i x) (W x) = 0 := side_zero.mpr (by
      simpa using (c.pos i hi x hx).le)
    apply side_zero.mp
    simpa only [address,le_refl,hx,and_self,ite_true,z] using h
  intro h
  funext j z
  by_cases a : j ≤ i ∧ z ∈ D
  · simp only [address,a,ite_true]
    obtain ⟨ji,hz⟩ := a
    have hj := ji.trans hi
    apply side_stable (c.pos j hj x hx) (c.pos j hj z hz)
      ((c.tiny hi hx hy h).trans (c.anti i hi j ji x hx))
    by_cases e : |W x-W z| ≤ R j z
    · exact Or.inl ⟨c.tiny hj hz (c.sub hx) e,c.same j hj z hz x hx e⟩
    right
    have ne : ¬ |W z-W x| ≤ R j x := by
      intro le
      apply e
      rw [abs_sub_comm,c.same j hj x hx z hz le]
      exact le
    constructor
    · rcases c.gap j hj z hz x (c.sub hx) with t|t
      · linarith only [t,not_le.mp e,c.pos j hj z hz]
      exact t
    rw [abs_sub_comm]
    rcases c.gap j hj x hx z (c.sub hz) with t|t
    · linarith only [t,not_le.mp ne,c.pos j hj x hx]
    exact t
  simp only [address,a,ite_false]

theorem Frame.cell_eq (c : Frame P D W R L) (hi : i ≤ L) (hx : x ∈ D) :
    cell P (address D W R i) (address D W R i x) = band P W (R i x) x := by
  ext y
  simp only [mem_cell,band,mem_filter]
  exact and_congr_right (fun hy => c.tag hi hx hy)

theorem index_mono (D : Finset ι) (R : ℕ → ι → ℝ) (i : ℕ) (h : W y ≤ W x) :
    indexAt D W R i y ≤ indexAt D W R i x := sum_le_sum fun _ _ => side_mono h

theorem Frame.index_eq (c : Frame P D W R L) (hi : i ≤ L) (hx : x ∈ D) (hy : y ∈ D)
    (e : |W y-W x| ≤ R i x) : indexAt D W R i y = indexAt D W R i x := by
  have h := (c.tag hi hx (c.sub hy)).mpr e
  refine sum_congr rfl fun z hz => ?_
  simpa [address,hz] using congrFun (congrFun h i) z

theorem Frame.index_lt (c : Frame P D W R L) (hi : i ≤ L) (hx : x ∈ D) (hy : y ∈ D) :
    indexAt D W R i y < indexAt D W R i x ↔ R i x < |W y-W x| ∧ W y < W x := by
  constructor
  · intro e
    exact ⟨lt_of_not_ge fun t => e.ne (c.index_eq hi hx hy t),
      lt_of_not_ge fun t => e.not_ge (index_mono _ _ _ t)⟩
  rintro ⟨h,t⟩
  refine sum_lt_sum (fun _ _ => side_mono t.le) ⟨x,hx,?_⟩
  have z : side (W x) (R i x) (W x) = 0 := side_zero.mpr (by
    simpa using (c.pos i hi x hx).le)
  rw [z]
  rw [abs_of_neg (sub_neg.mpr t)] at h
  have p := c.pos i hi x hx
  unfold side
  split_ifs <;> linarith

#print axioms Frame.index_lt
end Erdos657.Geometry.Tree
