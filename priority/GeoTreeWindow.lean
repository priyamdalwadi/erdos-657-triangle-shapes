import ZoomTreeTail

/-!
# Predicting rank from an unrounded position

Upper and lower ranks of the tied group bracket the prediction.
Only ties on the target side cost anything.
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset Erdos657.Packing Erdos657.Geometry.Grid
open scoped Classical
variable {ι α β : Type} {P : Finset ι} {q r : ι → α} {f W : ι → ℝ} {x : ι}

theorem Ordered.neg (h : Ordered P q r f) : Ordered P q r (-f) :=
  ⟨h.1, fun x hx y hy e => congrArg Neg.neg (h.2 x hx y hy e)⟩

theorem Sync.neg {p : ι → β} {b : ι → ι}
    (h : Sync P b q f p W) : Sync P b q (-f) p (-W) := by
  intro x hx y hy
  refine ⟨(h x hx y hy).1,fun e => ?_⟩
  simp only [Pi.neg_apply,neg_le_neg_iff]
  exact (h y hy x hx).2 e.symm

def tie (P : Finset ι) (q : ι → α) (f : ι → ℝ) (x : ι) :=
  (cell P q (q x)).filter fun y => f y = f x

theorem rank_sum (hx : x ∈ P) (q : ι → α) (f : ι → ℝ) :
    frac P q f x + frac P q (-f) x =
      1 + (tie P q f x).card / ((cell P q (q x)).card:ℝ) := by
  have p : 0 < ((cell P q (q x)).card:ℝ) := Nat.cast_pos.mpr (cell_pos hx)
  have un : initial P q f x ∪ initial P q (-f) x = cell P q (q x) := by
    ext y
    simp only [initial,mem_union,mem_filter,Pi.neg_apply,neg_le_neg_iff,← and_or_left,
      le_total,and_true]
  have it : initial P q f x ∩ initial P q (-f) x = tie P q f x := by
    ext y
    simp only [initial,tie,mem_inter,mem_filter,Pi.neg_apply,neg_le_neg_iff,
      le_antisymm_iff (a := f y) (b := f x)]
    tauto
  have hd := card_union_add_card_inter (initial P q f x) (initial P q (-f) x)
  rw [un,it] at hd
  rw [frac,frac,← add_div,← Nat.cast_add,← hd,Nat.cast_add,add_div,div_self p.ne']

theorem rank_bracket (hx : x ∈ P) (q : ι → α)
    (h : ∀ u ∈ P, ∀ v ∈ P, W u ≤ W v → f u ≤ f v) :
    frac P q W x ≤ frac P q f x ∧ 1 - frac P q W x ≤ frac P q (-f) x := by
  have l (U V : ι → ℝ) (m : ∀ y ∈ P, U y ≤ U x → V y ≤ V x) :
      frac P q U x ≤ frac P q V x := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    refine card_le_card fun y hy => ?_
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,m _ (mem_cell.mp hy).1 e⟩
  refine ⟨l W f (fun y hy => h y hy x hx),le_trans ?_ (l (-W) (-f) ?_)⟩
  · have eq := rank_sum hx q W
    have nn : 0 ≤ (tie P q W x).card / ((cell P q (q x)).card:ℝ) := by positivity
    linarith only [eq,nn]
  intro y hy e
  exact neg_le_neg (h _ hx _ hy (neg_le_neg_iff.mp e))

theorem two_errors {t u u' v v' ε : ℝ} (lo : t ≤ u) (hi : 1 - t ≤ u')
    (tie : v + v' ≤ 1 + ε/2) (bad : ε < |t-v|) :
    ε/2 ≤ |u-v| + |u'-v'| := by
  rcases lt_abs.mp bad with l|l
  · linarith only [l,lo,abs_nonneg (u-v),le_abs_self (u-v),abs_nonneg (u'-v')]
  linarith only [l,hi,tie,le_abs_self (u'-v'),abs_nonneg (u-v)]

theorem double_charge {γ : Type} (S : γ → Finset ι) (a : γ → ι → ι) (h : ι → ι → ℝ)
    (v w v' w' : ι → ℝ) (g : γ) {ε : ℝ} (he : 0 < ε)
    (pred : ∀ x ∈ S g, ε < |h x (a g x)| →
      ε/2 ≤ |w x - v (a g x)| + |w' x - v' (a g x)|) :
    ((S g).card:ℝ)^2 ≤ 2 * ((low S a h ε g).card:ℝ)^2 +
      4 * (drift (S g) (a g) v w ^ 2 + drift (S g) (a g) v' w' ^ 2) / (ε/2) ^ 2 := by
  let u (x : ι) := |w x - v (a g x)| + |w' x - v' (a g x)|
  have nn (x : ι) : 0 ≤ u x := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have e : drift (S g) (a g) (fun _ => 0) u =
      drift (S g) (a g) v w + drift (S g) (a g) v' w' := by
    simp only [drift,sub_zero,abs_of_nonneg (nn _),u,sum_add_distrib]
  have test (x : ι) (hx : x ∈ S g) (bad : ε < |h x (a g x)|) : ε/2 ≤ |u x - 0| := by
    rw [sub_zero,abs_of_nonneg (nn x)]
    exact pred x hx bad
  refine (drift_charge S a h (fun _ => 0) u g (half_pos he) test).trans ?_
  · rw [e]
    refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    nlinarith only [sq_nonneg (drift (S g) (a g) v w - drift (S g) (a g) v' w')]


#print axioms double_charge
end Erdos657.Geometry.Tree
