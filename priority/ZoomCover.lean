import ZoomRanks

/-!
# An affine tube admits a cover by a single common partition

Bin the first coordinate in a metric net and the second by the four
signed ranks. The partition is fixed before choosing a slope. Relative
error scales correctly even for slopes arbitrarily close to zero.
-/

noncomputable section
namespace Erdos657.Geometry.Zoom
open Finset
open scoped Classical

variable {ι α : Type} {P : Finset ι} {q : ι → α} {X Y : ι → ℂ}
  {u : α → ℂ} {m : ℕ} {r : ℝ}

abbrev Sign := Bool × Bool

def scalar (i : Sign) (z : ℂ) : ℝ :=
  let a := if i.1 then z.re else z.im
  if i.2 then a else -a

theorem scalar_upper (i : Sign) (z w : ℂ) : scalar i z ≤ scalar i w + ‖z-w‖ := by
  have x := abs_le.mp (Complex.abs_re_le_norm (z-w))
  have y := abs_le.mp (Complex.abs_im_le_norm (z-w))
  simp only [Complex.sub_re,Complex.sub_im] at x y
  rcases i with ⟨i,j⟩
  cases i <;> cases j <;> simp [scalar] <;> linarith

theorem scalar_norm {z w : ℂ} (h : ∀ i, scalar i z ≤ scalar i w + r) :
    ‖z-w‖ ≤ 2*r := by
  have x := h (true,true)
  have y := h (true,false)
  have x' := h (false,true)
  have y' := h (false,false)
  simp [scalar] at x y x' y'
  have re : |z.re-w.re| ≤ r := abs_le.mpr (by constructor <;> linarith)
  have im : |z.im-w.im| ≤ r := abs_le.mpr (by constructor <;> linarith)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,two_mul]
  exact add_le_add re im

def code (P : Finset ι) (q : ι → α) (Y : ι → ℂ) (m : ℕ) (x : ι) :=
  (q x,fun i => level P (fun x => scalar i (Y x)) m x)

theorem code_card (P : Finset ι) (q : ι → α) (Y : ι → ℂ) (m : ℕ) :
    (P.image (code P q Y m)).card ≤ (P.image q).card * (m+1)^4 := by
  have sub : P.image (code P q Y m) ⊆ P.image q ×ˢ (univ : Finset (Sign → Fin (m+1))) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem q hx,mem_univ _⟩
  exact (card_le_card sub).trans_eq (by simp [Sign])

def meet (P : Finset ι) (q : ι → α) (X Y : ι → ℂ) (r : ℝ) (m : ℕ)
    (c b : ℂ) (l : α × (Sign → Fin (m+1))) :=
  ∃ z ∈ P, code P q Y m z = l ∧ ‖Y z-(c*X z+b)‖ ≤ ‖c‖*r

theorem cover (ap : ∀ x ∈ P, ‖X x-u (q x)‖ ≤ r) (m : ℕ) (c b : ℂ) :
    (P.filter fun x => meet P q X Y r m c b (code P q Y m x)).card ≤
      (P.filter fun x => ‖Y x-(c*X x+b)‖ ≤ ‖c‖*(5*r)).card +
        4*(P.image q).card*step P m := by
  let center (a : α) := c*u a+b
  let F (i : Sign) (x : ι) := scalar i (Y x)
  let T (i : Sign) (a : α) := scalar i (center a) + 2*(‖c‖*r)
  let spill (i : Sign) := overflow P q (F i) m (T i)
  have sh (x) (hx : x ∈ P) : ‖c*X x+b-center (q x)‖ ≤ ‖c‖*r := by
    simp only [center,add_sub_add_right_eq_sub,← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (ap _ hx) (norm_nonneg _)
  have size : (univ.biUnion spill).card ≤ 4*(P.image q).card*step P m := by
    refine card_biUnion_le.trans ((sum_le_sum fun i _ =>
      overflow_bound P q (F i) m (T i)).trans_eq ?_)
    simp [Sign,mul_assoc]
  refine le_trans ?_ (Nat.add_le_add le_rfl size)
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  obtain ⟨hx,z,hz,e,h⟩ := mem_filter.mp hx
  have eq : q z = q x := congrArg Prod.fst e
  have close : ‖Y z-center (q x)‖ ≤ 2*(‖c‖*r) := by
    rw [← eq,two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (c*X z+b) _).trans (add_le_add h (sh z hz))
  by_cases bad : x ∈ univ.biUnion spill
  · exact mem_union_right _ bad
  refine mem_union_left _ (mem_filter.mpr ⟨hx,?_⟩)
  have small : ‖Y x-center (q x)‖ ≤ 2*(2*(‖c‖*r)) := by
    apply scalar_norm
    intro i
    by_contra! large
    refine bad (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx,large,z,hz,eq,?_,?_⟩⟩)
    · exact (congrFun (congrArg Prod.snd e) i).symm
    exact (scalar_upper i (Y z) (center (q x))).trans (by unfold T; linarith)
  have shift := sh x hx
  rw [norm_sub_rev] at shift
  exact (norm_sub_le_norm_sub_add_norm_sub _ (center (q x)) _).trans
    ((add_le_add small shift).trans_eq (by ring))

#print axioms cover
end Erdos657.Geometry.Zoom
