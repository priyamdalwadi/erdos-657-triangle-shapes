import GridTube
import GridSupport
import IsleProjection

/-!
# One finite partition for intervals of arbitrary scale

An upper rank uses the full mass of ties. An upper cut can therefore
spill at most one rank step above its threshold. Apply the same test
to the negative coordinate for the opposite endpoint.
-/

noncomputable section
namespace Erdos657.Geometry.Zoom
open Finset
open scoped Classical

variable {ι α : Type} {P : Finset ι} {q : ι → α} {f : ι → ℝ} {m : ℕ}

def step (P : Finset ι) (m : ℕ) := P.card / (m+1) + 1

theorem step_bounds (P : Finset ι) (m : ℕ) :
    P.card < step P m * (m+1) ∧ step P m * (m+1) ≤ P.card + (m+1) := by
  have r := Nat.mod_lt P.card (by omega : 0 < m+1)
  have e := Nat.mod_add_div P.card (m+1)
  unfold step
  rw [mul_comm, mul_add, mul_one]
  omega

def level (P : Finset ι) (f : ι → ℝ) (m : ℕ) (x : ι) : Fin (m+1) :=
  ⟨(P.filter fun y => f y ≤ f x).card / step P m,
    (Nat.div_lt_iff_lt_mul (show 0 < step P m from Nat.succ_pos _)).mpr (by
      rw [mul_comm]
      exact (card_le_card (filter_subset _ _)).trans_lt (step_bounds P m).1)⟩

theorem level_bound {x z : ι} (h : level P f m x = level P f m z) :
    (P.filter fun y => f y ≤ f x).card ≤
      (P.filter fun y => f y ≤ f z).card + step P m := by
  let a := (P.filter fun y => f y ≤ f x).card
  let b := (P.filter fun y => f y ≤ f z).card
  let d := step P m
  have hd : 0 < d := Nat.succ_pos _
  have e : a / d = b / d := congrArg Fin.val h
  have ha := Nat.mod_add_div a d
  rw [e] at ha
  have hb := Nat.mod_add_div b d
  have hm := Nat.mod_lt a hd
  change a ≤ b + d
  omega

def overflow (P : Finset ι) (q : ι → α) (f : ι → ℝ) (m : ℕ) (t : α → ℝ) :=
  P.filter fun x => t (q x) < f x ∧
    ∃ z ∈ P, q z = q x ∧ level P f m x = level P f m z ∧ f z ≤ t (q x)

theorem overflow_bound (P : Finset ι) (q : ι → α) (f : ι → ℝ) (m : ℕ) (t : α → ℝ) :
    (overflow P q f m t).card ≤ (P.image q).card * step P m := by
  let S := overflow P q f m t
  have maps : Set.MapsTo q (S : Set ι) (P.image q) :=
    fun x hx => mem_image_of_mem _ (mem_filter.mp hx).1
  rw [card_eq_sum_card_fiberwise maps,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun a _ => ?_
  let T := S.filter fun x => q x = a
  rcases T.eq_empty_or_nonempty with ht|ht
  · exact (show T.card ≤ _ by rw [ht,card_empty]; omega)
  obtain ⟨x,hx,hi⟩ := exists_max_image T f ht
  obtain ⟨hx,xe⟩ := mem_filter.mp hx
  obtain ⟨_,xlt,z,_,_,eq,hz⟩ := mem_filter.mp hx
  let A := P.filter fun y => f y ≤ f z
  let B := P.filter fun y => f y ≤ f x
  have dis : Disjoint A T := by
    refine disjoint_left.mpr fun y hy h => ?_
    obtain ⟨h,ye⟩ := mem_filter.mp h
    have bad := (mem_filter.mp h).2.1
    rw [ye,← xe] at bad
    exact bad.not_ge ((mem_filter.mp hy).2.trans hz)
  have sub : A ∪ T ⊆ B := by
    have e : f z ≤ f x := hz.trans xlt.le
    intro y hy
    rcases mem_union.mp hy with h|h
    · exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans e⟩
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,hi y h⟩
  have bound : A.card + T.card ≤ A.card + step P m := by
    rw [← card_union_of_disjoint dis]
    exact (card_le_card sub).trans (level_bound eq)
  exact Nat.le_of_add_le_add_left bound

#print axioms overflow_bound
end Erdos657.Geometry.Zoom
