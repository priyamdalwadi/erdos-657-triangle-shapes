import GridEnergy

/-!
# Addresses recording the successive covering disks

Recording all previous labels gives genuine partitions even when the
original disks from different levels cross. Points outside the retained
set have the empty address so they cannot inflate any child count.
-/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Geometry.Grid
open scoped Classical

variable {ι α : Type} {P W : Finset ι} {N : ℕ → ℕ} {r : ℕ → ι → α}
  {L i j : ℕ} {x y : ι}

def paths (N : ℕ → ℕ) (i : ℕ) := ∏ j ∈ range i, (N j + 1)

theorem paths_pos (N : ℕ → ℕ) (i : ℕ) : 0 < paths N i :=
  prod_pos fun _ _ => Nat.succ_pos _

def stamp (r : ℕ → ι → α) (i : ℕ) (x : ι) :=
  fun j => if j < i then some (r j x) else none

theorem stamp_zero (r : ℕ → ι → α) (x : ι) :
    stamp r 0 x = fun _ => none := by funext; simp [stamp]

theorem stamp_eq : stamp r i x = stamp r i y ↔ ∀ j < i, r j x = r j y := by
  constructor
  · intro e j hj
    simpa [stamp,hj] using congrFun e j
  intro e
  funext j
  by_cases h : j < i
  · simp [stamp,h,e j h]
  simp [stamp,h]

theorem stamp_refines (P : Finset ι) (r : ℕ → ι → α) (h : i ≤ j) :
    Refines P (stamp r i) (stamp r j) :=
  fun _ _ _ _ e => stamp_eq.mpr fun t ht => stamp_eq.mp e t (ht.trans_le h)

theorem stamp_count {A : ℕ → Finset α} (labels : ∀ j < L, ∀ x ∈ W, r j x ∈ A j)
    (cnt : ∀ j < L, (A j).card ≤ N j) (hi : i ≤ L) :
    (W.image (stamp r i)).card ≤ paths N i := by
  induction i with
  | zero =>
    have s : W.image (stamp r 0) ⊆ {fun _ => none} := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact mem_singleton.mpr (stamp_zero r x)
    simpa [paths] using card_le_card s
  | succ i ih =>
    let add (p : (ℕ → Option α) × α) (j : ℕ) :=
      if j = i then some p.2 else p.1 j
    have s : W.image (stamp r (i+1)) ⊆ (W.image (stamp r i) ×ˢ A i).image add := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      refine mem_image.mpr ⟨(stamp r i x,r i x),mem_product.mpr
        ⟨mem_image_of_mem _ hx,labels _ hi _ hx⟩,?_⟩
      funext j
      by_cases e : j = i
      · simp [add,stamp,e]
      simp [add,stamp,e,show j < i+1 ↔ j < i by omega]
    refine ((card_le_card s).trans card_image_le).trans ?_
    rw [card_product,paths,prod_range_succ]
    exact Nat.mul_le_mul (ih (by omega)) ((cnt _ hi).trans (Nat.le_succ _))

def pathLabel (W : Finset ι) (r : ℕ → ι → α) (i : ℕ) (x : ι) :=
  if x ∈ W then stamp r i x else fun _ => none

theorem path_zero (W : Finset ι) (r : ℕ → ι → α) (x : ι) :
    pathLabel W r 0 x = fun _ => none := by simp [pathLabel,stamp_zero]

theorem path_eq (hx : x ∈ W) (hy : y ∈ W) :
    pathLabel W r i x = pathLabel W r i y ↔ ∀ j < i, r j x = r j y := by
  simp only [pathLabel,hx,hy,ite_true,stamp_eq]

theorem path_prev (W : Finset ι) (r : ℕ → ι → α) (x : ι) (ij : i ≤ j) :
    pathLabel W r i x = fun k => if k < i then pathLabel W r j x k else none := by
  funext k
  by_cases hx : x ∈ W
  · by_cases ki : k < i
    · simp [pathLabel,stamp,hx,ki,ki.trans_le ij]
    simp [pathLabel,stamp,hx,ki]
  simp [pathLabel,hx]

theorem path_refines (P W : Finset ι) (r : ℕ → ι → α) (h : i ≤ j) :
    Refines P (pathLabel W r i) (pathLabel W r j) := by
  intro x _ y _ e
  rw [path_prev W r x h,path_prev W r y h,e]

theorem path_child (hx : x ∈ W) :
    pathLabel W r (i+1) y = pathLabel W r (i+1) x ↔
      y ∈ W ∧ pathLabel W r i y = pathLabel W r i x ∧ r i y = r i x := by
  constructor
  · intro eq
    have hy : y ∈ W := by
      by_contra no
      have e := congrFun eq i
      simp [pathLabel,stamp,hx,no] at e
    exact ⟨hy,(path_eq hy hx).mpr fun _ h => (path_eq hy hx).mp eq _ (Nat.lt_succ_of_lt h),
      (path_eq hy hx).mp eq i (Nat.lt_succ_self _)⟩
  rintro ⟨hy,e,t⟩
  refine (path_eq hy hx).mpr fun j hj => ?_
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with q|q
  · rwa [q]
  exact (path_eq hy hx).mp e j q

theorem path_parent (sub : W ⊆ P) (hx : x ∈ W) :
    cell W (stamp r i) (stamp r i x) ⊆ cell P (pathLabel W r i) (pathLabel W r i x) := by
  intro y hy
  obtain ⟨hy,e⟩ := mem_cell.mp hy
  exact mem_cell.mpr ⟨sub hy,(path_eq hy hx).mpr (stamp_eq.mp e)⟩

#print axioms path_child
end Erdos657.Geometry.Shells
