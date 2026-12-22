import ZoomTreeOrder

/-!
# A rank interval has small mass

Ties are charged once per parent. The total budget therefore permits
large ties in an exceptional collection of parents.
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset Erdos657.Packing Erdos657.Geometry.Grid
open scoped Classical

variable {ι α : Type} {P : Finset ι} {q : ι → α} {f : ι → ℝ}
  {t ε : ℝ}

def Thin (P : Finset ι) (q : ι → α) (f : ι → ℝ) (ε : ℝ) : Prop :=
  ∃ u : α → ℝ, (∀ a ∈ P.image q, 0 ≤ u a) ∧
    (∀ x ∈ P, (((cell P q (q x)).filter fun y => f y = f x).card:ℝ) ≤ u (q x)) ∧
    ∑ a ∈ P.image q, u a ≤ ε * P.card

theorem sum_cells (P : Finset ι) (q : ι → α) (D : Finset ι) (sub : D ⊆ P) :
    ∑ a ∈ P.image q, ((cell D q a).card:ℝ) = D.card := by
  have m : Set.MapsTo q (D : Set ι) (P.image q) := fun _ h => mem_image_of_mem _ (sub h)
  simpa only [cell,sum_const,nsmul_eq_mul,mul_one] using
    (sum_fiberwise_of_maps_to m (fun _ => (1:ℝ)))

theorem thin_of_uniform (he : 0 ≤ ε)
    (h : ∀ x ∈ P, (((cell P q (q x)).filter fun y => f y = f x).card:ℝ) ≤
      ε * (cell P q (q x)).card) : Thin P q f ε := by
  refine ⟨fun a => ε * (cell P q a).card, fun a _ => by positivity, h, ?_⟩
  rw [← mul_sum,sum_cells _ _ _ (Subset.refl P)]

theorem interval_cell (a : α) (u : ℝ) (hu : 0 ≤ u) (he : 0 ≤ ε)
    (ties : ∀ x ∈ cell P q a, (((cell P q a).filter fun y => f y = f x).card:ℝ) ≤ u)
    (t : ℝ) :
    (((cell P q a).filter fun y => |t - frac P q f y| ≤ ε).card:ℝ) ≤
      2 * ε * (cell P q a).card + u := by
  let A := cell P q a
  let B := A.filter fun y => |t - frac P q f y| ≤ ε
  change (B.card:ℝ) ≤ 2 * ε * A.card + u
  rcases B.eq_empty_or_nonempty with e|hb
  · rw [e,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨x,hx,lo⟩ := exists_min_image B f hb
  obtain ⟨y,hy,hi⟩ := exists_max_image B f hb
  obtain ⟨xa,ex⟩ := mem_filter.mp hx
  obtain ⟨ya,ey⟩ := mem_filter.mp hy
  have e1 := (mem_cell.mp xa).2
  have e2 := (mem_cell.mp ya).2
  let I (z : ι) := A.filter fun w => f w ≤ f z
  have sub : I x ⊆ I y := by
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,le_trans (mem_filter.mp hz).2 (hi x hx)⟩
  have cover : B ⊆ (I y \ I x) ∪ (A.filter fun z => f z = f x) := by
    intro z hz
    have za := (mem_filter.mp hz).1
    rcases (lo z hz).eq_or_lt with e|h
    · exact mem_union_right _ (mem_filter.mpr ⟨za,e.symm⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨za,hi z hz⟩,
      fun bad => h.not_ge (mem_filter.mp bad).2⟩)
  have le := Nat.cast_le (α := ℝ) |>.mpr
    ((card_le_card cover).trans (card_union_le _ _))
  rw [card_sdiff_of_subset sub,Nat.cast_add,Nat.cast_sub (card_le_card sub)] at le
  refine le.trans (add_le_add ?_ (ties x xa))
  have hp : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨x,xa⟩)
  rw [frac,initial,e1] at ex
  rw [frac,initial,e2] at ey
  change |t - (I x).card / (A.card:ℝ)| ≤ ε at ex
  change |t - (I y).card / (A.card:ℝ)| ≤ ε at ey
  have ll := (le_div_iff₀ hp).mp (sub_le_comm.mp (abs_le.mp ex).2)
  have rr := (div_le_iff₀ hp).mp (le_sub_comm.mp (abs_le.mp ey).1)
  linarith only [ll,rr]

theorem Thin.interval (thin : Thin P q f ε) (he : 0 ≤ ε) (t : α → ℝ) :
    ((P.filter fun y => |t (q y) - frac P q f y| ≤ ε).card:ℝ) ≤ 3 * ε * P.card := by
  obtain ⟨u,nn,ties,tot⟩ := thin
  let D := P.filter fun y => |t (q y) - frac P q f y| ≤ ε
  have h (a : α) (ha : a ∈ P.image q) :
      ((cell D q a).card:ℝ) ≤ 2 * ε * (cell P q a).card + u a := by
    have eq : cell D q a = (cell P q a).filter fun y => |t a - frac P q f y| ≤ ε := by
      ext x
      simp only [D,mem_cell,mem_filter]
      by_cases e : q x = a <;> simp [e,and_assoc]
    rw [eq]
    apply interval_cell a _ (nn a ha) he
    intro x hx
    obtain ⟨hx,e⟩ := mem_cell.mp hx
    exact e ▸ ties x hx
  have l := sum_le_sum h
  rw [sum_cells _ _ D (filter_subset _ _),sum_add_distrib,← mul_sum,
    sum_cells _ _ _ (Subset.refl P)] at l
  exact l.trans (by linarith only [tot])

#print axioms Thin.interval
end Erdos657.Geometry.Tree
