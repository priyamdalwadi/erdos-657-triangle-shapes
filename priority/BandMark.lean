import BandHeight

/-! # Six classes suffice on each motion domain -/

noncomputable section
namespace Erdos657.Geometry.Bands
open Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {X : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {g : Turn K} {p : Quad K}
  {M C H J D : ℕ} {r d δ B η ε : ℝ}


variable {Z : Plane K → ℂ} {a : Plane K → Plane K}
  {S : Finset (Plane K)} {b c u : ℂ} {x y : Plane K}


def mark (X Z : Plane K → ℂ) (a : Plane K → Plane K) (b u : ℂ) (r : ℝ) (x : Plane K) :
    Bool × Fin 3 :=
  (decide (‖b‖*r ≤ ‖b*X x+u‖),
    if 4*‖Z (a x)‖ < ‖Z x‖ then 0 else if 4*‖Z x‖ < ‖Z (a x)‖ then 1 else 2)

theorem same_mark (hb : 0 < B) (hr : 0 < r)
    (hx : ‖X x‖ ≤ B) (hy : ‖X y‖ ≤ B)
    (hc : 1/2 ≤ ‖c‖) (hd : ‖c‖ ≤ 2)
    (e : Z (a x) = b*X x+c*Z x+u) (f : Z (a y) = b*X y+c*Z y+u)
    (eq : mark X Z a b u r x = mark X Z a b u r y) :
    relation X Z B r x y ∨ relation X Z B r (a x) (a y) ∨ relation X Z B r x (a x) := by
  have h := congrArg Prod.fst eq
  simp only [mark,decide_eq_decide] at h
  by_cases p : ‖b‖*r ≤ ‖b*X x+u‖
  case neg => exact Or.inl (Or.inl (affine_close hr p (mt h.mpr p)))
  have q := h.mp p
  have v := congrArg Prod.snd eq
  simp only [mark] at v
  by_cases m : 4*‖Z (a x)‖ < ‖Z x‖
  · have n : 4*‖Z (a y)‖ < ‖Z y‖ := by
      by_contra z
      simp only [ite_eq_left m,ite_eq_right z] at v
      split_ifs at v <;> contradiction
    obtain ⟨l,h⟩ := (dominant e hc hd).1 m
    obtain ⟨l',h'⟩ := (dominant f hc hd).1 n
    exact Or.inl (Or.inr ⟨affine_large hr hx hy p l' h,affine_large hr hy hx q l h'⟩)
  by_cases n : 4*‖Z x‖ < ‖Z (a x)‖
  · have m' : 4*‖Z y‖ < ‖Z (a y)‖ := by
      by_contra z
      simp only [ite_eq_right m,ite_eq_left n,ite_eq_right z] at v
      split_ifs at v <;> contradiction
    obtain ⟨l,h⟩ := (dominant e hc hd).2 n
    obtain ⟨l',h'⟩ := (dominant f hc hd).2 m'
    exact Or.inr (Or.inl (Or.inr ⟨affine_large hr hx hy p l' h,affine_large hr hy hx q l h'⟩))
  exact Or.inr (Or.inr (Or.inr ⟨(le_of_not_gt n).trans
    (mul_le_mul_of_nonneg_right (factor_le hb hr) (norm_nonneg _)),
    (le_of_not_gt m).trans (mul_le_mul_of_nonneg_right (factor_le hb hr) (norm_nonneg _))⟩))

theorem largest_mark (S : Finset (Plane K)) (q : Plane K → Bool × Fin 3) :
    ∃ T ⊆ S, S.card ≤ 6*T.card ∧ ∀ x ∈ T, ∀ y ∈ T, q x = q y := by
  let F i := S.filter fun x => q x = i
  obtain ⟨i,_,maxi⟩ := exists_max_image univ (fun i => (F i).card) univ_nonempty
  refine ⟨F i,filter_subset _ _,?_,fun x hx y hy =>
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩
  have maps : Set.MapsTo q S (univ : Finset (Bool × Fin 3)) := fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise maps]
  exact (sum_le_sum maxi).trans_eq (by simp [show (2:ℕ)*3 = 6 by decide])

#print axioms same_mark
end Erdos657.Geometry.Bands
