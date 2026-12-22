import GeoTreeWindow

/-!
# A rank interval charged only on the target side

The ordered cells use the whole population for normalization. A bound
on tied ranks is needed only at sites which occur as targets.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce
open Finset Erdos657.Packing Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {ι α β γ : Type} {P V : Finset ι} {G : Finset γ}
  {S : γ → Finset ι} {a : γ → ι → ι} {C I : ℕ} {ε : ℝ}

variable {q : ι → α} {f : ι → ℝ}

theorem interval_target (subV : V ⊆ P) (a : α) (u : ℝ) (hu : 0 ≤ u) (he : 0 ≤ ε)
    (ties : ∀ x ∈ cell V q a, (((cell P q a).filter fun y => f y = f x).card:ℝ) ≤ u)
    (t : ℝ) :
    (((cell V q a).filter fun y => |t - frac P q f y| ≤ ε).card:ℝ) ≤
      2 * ε * (cell P q a).card + u := by
  let A := cell P q a
  let B := (cell V q a).filter fun y => |t - frac P q f y| ≤ ε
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
    have m := mem_cell.mp (mem_filter.mp hz).1
    have za : z ∈ A := mem_cell.mpr ⟨subV m.1,m.2⟩
    rcases (lo z hz).eq_or_lt with e|h
    · exact mem_union_right _ (mem_filter.mpr ⟨za,e.symm⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨za,hi z hz⟩,
      fun bad => h.not_ge (mem_filter.mp bad).2⟩)
  have le := Nat.cast_le (α := ℝ) |>.mpr
    ((card_le_card cover).trans (card_union_le _ _))
  rw [card_sdiff_of_subset sub,Nat.cast_add,Nat.cast_sub (card_le_card sub)] at le
  refine le.trans (add_le_add ?_ (ties x xa))
  have hp : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_cell.mpr ⟨subV (mem_cell.mp xa).1,e1⟩⟩)
  rw [frac,initial,e1] at ex
  rw [frac,initial,e2] at ey
  change |t - (I x).card / (A.card:ℝ)| ≤ ε at ex
  change |t - (I y).card / (A.card:ℝ)| ≤ ε at ey
  have ll := (le_div_iff₀ hp).mp (sub_le_comm.mp (abs_le.mp ex).2)
  have rr := (div_le_iff₀ hp).mp (le_sub_comm.mp (abs_le.mp ey).1)
  linarith only [ll,rr]

theorem target_rank (subV : V ⊆ P)
    (ties : ∀ x ∈ V, ((tie P q f x).card:ℝ) ≤ ε/2 * (cell P q (q x)).card)
    (he : 0 ≤ ε) (t : α → ℝ) :
    ((V.filter fun y => |t (q y) - frac P q f y| ≤ ε).card:ℝ) ≤ 3 * ε * P.card := by
  let u (a) := ε * (cell P q a).card
  have nn (a) (_ : a ∈ P.image q) : 0 ≤ u a := by unfold u; positivity
  have tot : ∑ a ∈ P.image q, u a ≤ ε * P.card := by
    unfold u
    rw [← mul_sum,sum_cells _ _ _ (Subset.refl _)]
  let D := V.filter fun y => |t (q y) - frac P q f y| ≤ ε
  have h (a : α) (ha : a ∈ P.image q) :
      ((cell D q a).card:ℝ) ≤ 2 * ε * (cell P q a).card + u a := by
    have eq : cell D q a = (cell V q a).filter fun y => |t a - frac P q f y| ≤ ε := by
      ext x
      simp only [D,mem_cell,mem_filter]
      by_cases e : q x = a <;> simp [e,and_assoc]
    rw [eq]
    apply interval_target subV a _ (nn a ha) he
    intro x hx
    obtain ⟨hx,e⟩ := mem_cell.mp hx
    rw [← e]
    exact (ties x hx).trans (mul_le_mul_of_nonneg_right (half_le_self he) (Nat.cast_nonneg _))
  have l := sum_le_sum h
  rw [sum_cells _ _ D ((filter_subset _ _).trans subV),sum_add_distrib,← mul_sum,
    sum_cells _ _ _ (Subset.refl P)] at l
  exact l.trans (by linarith only [tot])


#print axioms target_rank
end Erdos657.Geometry.IslandForce
