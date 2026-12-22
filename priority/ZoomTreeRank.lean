import GridBudget

/-!
# Conditional ranks on a finite tree

The rank of a point is the fraction of its parent up through its
own child, in the chosen order. Passing to any subpopulation can
change ranks only at a cost in the partition energy increment.
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset Erdos657.Packing Erdos657.Geometry.Grid
open scoped Classical

variable {ι α β : Type} {P D : Finset ι} {q : ι → α} {r : ι → β} {f : ι → ℝ}

def initial (P : Finset ι) (q : ι → α) (f : ι → ℝ) (x : ι) :=
  (cell P q (q x)).filter fun y => f y ≤ f x

def frac (P : Finset ι) (q : ι → α) (f : ι → ℝ) (x : ι) :=
  ((initial P q f x).card:ℝ) / (cell P q (q x)).card

def Ordered (P : Finset ι) (q : ι → α) (r : ι → β) (f : ι → ℝ) :=
  Refines P q r ∧ ∀ x ∈ P, ∀ y ∈ P, r x = r y → f x = f y

def shift (P D : Finset ι) (q : ι → α) (f : ι → ℝ) :=
  ∑ x ∈ D, |frac D q f x-frac P q f x|

theorem row_ratio (P D : Finset ι) (q : ι → α) (x : ι) :
    row P q D x = (cell D q (q x)).card * ((P.card:ℝ) / (cell P q (q x)).card) := by
  simp only [row,weight,eq_comm (a := q x),← sum_filter,sum_const,nsmul_eq_mul,cell]

theorem initial_sum (sub : D ⊆ P) (ord : Ordered P q r f) (x : ι) :
    ∑ y ∈ initial P q f x, row P r D y = (P.card:ℝ) * (initial D q f x).card := by
  let t (y : ι) := if q y = q x ∧ f y ≤ f x then (1:ℝ) else 0
  have h := row_test sub t (q := r) (fun y hy z hz he => by
    simp only [t,ord.1 y hy z hz he,ord.2 y hy z hz he])
  simp only [t,ite_mul,one_mul,zero_mul,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  simp only [initial,cell,filter_filter]
  exact h

theorem local_shift (sub : D ⊆ P) (ord : Ordered P q r f) {x : ι} (hx : x ∈ D) :
    P.card * ((cell D q (q x)).card * |frac D q f x-frac P q f x|) ≤
      ∑ y ∈ cell P q (q x), |row P r D y-row P q D y| := by
  have pos : 0 < ((cell D q (q x)).card:ℝ) := Nat.cast_pos.mpr (cell_pos hx)
  have e : ∑ y ∈ initial P q f x, row P q D y =
      (initial P q f x).card * (row P q D x) := by
    exact (sum_congr rfl (fun y hy => row_eq P D ((mem_cell.mp
      (mem_filter.mp hy).1).2))).trans (by rw [sum_const,nsmul_eq_mul]; rfl)
  have id : ∑ y ∈ initial P q f x, (row P r D y-row P q D y) =
      P.card*((cell D q (q x)).card*(frac D q f x-frac P q f x)) := by
    rw [sum_sub_distrib,initial_sum sub ord,e,row_ratio,frac,frac,mul_sub,
      mul_div_cancel₀ _ pos.ne']
    ring
  have h := abs_sum_le_sum_abs (fun y => row P r D y-row P q D y) (initial P q f x)
  rw [id,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ P.card),
    abs_of_nonneg pos.le] at h
  exact h.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _))

theorem shift_sq (sub : D ⊆ P) (ord : Ordered P q r f) :
    shift P D q f ^ 2 ≤ cost P r D-cost P q D := by
  rcases P.eq_empty_or_nonempty with e|hp
  · have ed : D = ∅ := Subset.antisymm (by rwa [← e]) (empty_subset _)
    simp [ed,shift,cost]
  have pos : 0 < (P.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hp)
  let u (x : ι) := row P r D x-row P q D x
  let v (x : ι) := |frac D q f x-frac P q f x|
  have h (a : α) (_ : a ∈ P.image q) :
      (P.card:ℝ)*(∑ x ∈ cell D q a, v x) ≤ ∑ x ∈ cell P q a, |u x| := by
    rcases (cell D q a).eq_empty_or_nonempty with he|hd
    · rw [he,sum_empty,mul_zero]
      exact sum_nonneg fun _ _ => abs_nonneg _
    obtain ⟨x,hx,top⟩ := exists_max_image _ v hd
    obtain ⟨hx,e⟩ := mem_cell.mp hx
    have hit := local_shift sub ord hx
    have v' : ∑ z ∈ cell D q a, v z ≤ (cell D q a).card * v x := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum top
    rw [e] at hit
    exact (mul_le_mul_of_nonneg_left v' pos.le).trans hit
  have maps : Set.MapsTo q (D : Set ι) (P.image q) := fun _ h => mem_image_of_mem _ (sub h)
  have mp : Set.MapsTo q (P : Set ι) (P.image q) := fun _ h => mem_image_of_mem _ h
  have le := sum_le_sum h
  unfold cell at le
  rw [← mul_sum,sum_fiberwise_of_maps_to maps,sum_fiberwise_of_maps_to mp] at le
  have cr : ∑ x ∈ P, row P r D x * row P q D x = P.card * cost P q D :=
    (sum_congr rfl fun _ _ => mul_comm _ _).trans
      (row_test sub _ fun x hx y hy e => row_eq _ _ (ord.1 x hx y hy e))
  have sqe : ∑ x ∈ P, |u x|^2 = P.card * (cost P r D-cost P q D) := by
    simp only [sq_abs,u,sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum,
      row_energy sub,cr]
    ring
  have cs := sum_mul_sq_le_sq_mul_sq P (fun _ => (1:ℝ)) (fun x => |u x|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sqe] at cs
  apply le_of_mul_le_mul_left _ (pow_pos pos 2)
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (mul_nonneg pos.le (sum_nonneg fun _ _ => abs_nonneg _))
    le 2).trans (cs.trans_eq (by ring))

#print axioms shift_sq
end Erdos657.Geometry.Tree
