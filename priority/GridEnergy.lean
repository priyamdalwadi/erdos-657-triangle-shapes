import Erdos657.PackingEnergy

/-!
# Energy of a finite partition

A cell has weight reciprocal to its population fraction. The row sum
over a domain is constant within each cell. Testing against these row
sums gives the lower bound and monotonicity under refinement.
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing
open scoped Classical

variable {ι α β : Type} {P D : Finset ι} {q : ι → α} {r : ι → β}

def cell (P : Finset ι) (q : ι → α) (a : α) := P.filter fun x => q x = a

def weight (P : Finset ι) (q : ι → α) (x y : ι) : ℝ :=
  if q x = q y then (P.card : ℝ) / (cell P q (q x)).card else 0

def cost (P : Finset ι) (q : ι → α) (D : Finset ι) : ℝ :=
  ∑ x ∈ D, ∑ y ∈ D, weight P q x y

/-- Equality of the fine labels forces equality of the coarse ones. -/
def Refines (P : Finset ι) (q : ι → α) (r : ι → β) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, r x = r y → q x = q y

theorem mem_cell {a : α} {x : ι} : x ∈ cell P q a ↔ x ∈ P ∧ q x = a :=
  mem_filter

theorem cell_pos {x : ι} (hx : x ∈ P) : 0 < (cell P q (q x)).card :=
  card_pos.mpr ⟨x,mem_cell.mpr ⟨hx,rfl⟩⟩

theorem weight_nonneg (P : Finset ι) (q : ι → α) (x y : ι) : 0 ≤ weight P q x y := by
  unfold weight
  split <;> positivity

theorem weight_symm (P : Finset ι) (q : ι → α) (x y : ι) :
    weight P q x y = weight P q y x := by
  by_cases e : q x = q y
  · simp only [weight,e,ite_true]
  simp [weight,e,Ne.symm e]

theorem cost_nonneg (P : Finset ι) (q : ι → α) (D : Finset ι) : 0 ≤ cost P q D :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => weight_nonneg _ _ _ _

theorem row_sum (q : ι → α) {x : ι} (hx : x ∈ P) :
    ∑ y ∈ P, weight P q x y = P.card := by
  have h : 0 < ((cell P q (q x)).card : ℝ) := Nat.cast_pos.mpr (cell_pos hx)
  simp only [weight, eq_comm (a := q x), ← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_div_cancel₀ _ h.ne'

theorem cost_full (P : Finset ι) (q : ι → α) :
    cost P q P = (P.card : ℝ)^2 := by
  rw [cost,sum_congr rfl (fun _ hx => row_sum q hx),sum_const,nsmul_eq_mul,sq]

theorem diagonal_sum (P : Finset ι) (q : ι → α) :
    ∑ x ∈ P, weight P q x x = (P.image q).card * (P.card : ℝ) := by
  have maps : Set.MapsTo q (P : Set ι) (P.image q) := fun _ hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to maps,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  refine (sum_congr rfl (g := fun _ => (P.card : ℝ) / (cell P q (q x)).card)
    fun y hy => ?_).trans ?_
  · simp only [weight,(mem_filter.mp hy).2,ite_true]
  rw [sum_const,nsmul_eq_mul]
  exact mul_div_cancel₀ _ (Nat.cast_pos.mpr (cell_pos hx)).ne'

def row (P : Finset ι) (q : ι → α) (D : Finset ι) (x : ι) : ℝ :=
  ∑ y ∈ D, weight P q x y

theorem row_eq (P D : Finset ι) {x y : ι} (he : q x = q y) :
    row P q D x = row P q D y := by simp only [row,weight,he]

theorem row_test (sub : D ⊆ P) (f : ι → ℝ) (hf : Refines P f q) :
    ∑ x ∈ P, f x * row P q D x = P.card * ∑ x ∈ D, f x := by
  simp only [row,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  calc
    _ = ∑ x ∈ P, weight P q y x * f y := by
      refine sum_congr rfl fun x hx => ?_
      rw [weight_symm P q y x,mul_comm]
      by_cases e : q x = q y
      · rw [hf x hx y (sub hy) e]
      · simp [weight,e]
    _ = _ := by rw [← sum_mul,row_sum q (sub hy)]

theorem row_energy (sub : D ⊆ P) (q : ι → α) :
    ∑ x ∈ P, row P q D x ^ 2 = P.card * cost P q D := by
  simp only [sq]
  exact row_test sub _ fun _ _ _ _ e => row_eq _ _ e

theorem cost_mono (sub : D ⊆ P) (h : Refines P q r) :
    cost P q D ≤ cost P r D := by
  rcases P.eq_empty_or_nonempty with e|hp
  · have : D = ∅ := Subset.antisymm (by rwa [← e]) (empty_subset _)
    simp [cost,this]
  have pos : 0 < (P.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hp)
  apply le_of_mul_le_mul_left _ pos
  have cross : ∑ x ∈ P, row P q D x * row P r D x = P.card * cost P q D :=
    row_test sub _ fun x hx y hy e => row_eq _ _ (h x hx y hy e)
  have s := sum_nonneg (s := P) fun x _ => sq_nonneg (row P r D x - row P q D x)
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum,row_energy sub] at s
  have cross' : ∑ x ∈ P, row P r D x * row P q D x = P.card * cost P q D :=
    (sum_congr rfl fun _ _ => mul_comm _ _).trans cross
  linarith only [s,cross']

theorem cost_lower (sub : D ⊆ P) (q : ι → α) :
    (D.card : ℝ)^2 ≤ cost P q D := by
  rcases P.eq_empty_or_nonempty with e|hp
  · have : D = ∅ := Subset.antisymm (by rwa [← e]) (empty_subset _)
    simp [cost,this]
  have pos : 0 < (P.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hp)
  have t := row_test sub (fun _ => 1) (q := q) (fun _ _ _ _ _ => rfl)
  have c := sum_mul_sq_le_sq_mul_sq P (fun _ => (1:ℝ)) (row P q D)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,row_energy sub] at t c
  rw [t,mul_pow,← mul_assoc,← sq] at c
  exact le_of_mul_le_mul_left c (pow_pos pos 2)

end Erdos657.Geometry.Grid
