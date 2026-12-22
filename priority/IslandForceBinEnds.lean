import IslandForceBinLayer

/-!
# Initial and terminal bounds for the logarithmic potential
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce.Bin
open Finset Erdos657.Packing Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {ι α β γ : Type} {P V U : Finset ι} {G : Finset γ}
  {S : γ → Finset ι} {a : γ → ι → ι} {C I L : ℕ}

variable {T : Finset ι} {A : ι → ι} {i : ℕ} {q : ℕ → ι → α}
  {F : ℕ → α → ℝ} {bad : ℕ → α → Prop} {v : ℕ → α → ι → ℝ}
  {B : ℕ → α → ι → ℤ} {D : ℕ → α → γ → ℤ} {g : γ}
  {x y w z : ι}

theorem Run.nonneg (h : Run U V T A q F B D v bad L g) (p : Cuts V q F L)
    (inj : Set.InjOn A (T : Set ι)) (x) (hx : x ∈ T) :
    0 ≤ bank U V T A q B D g L x := by
  let M := cell T (q L ∘ A) (q L (A x))
  have pos : 0 < (M.card:ℝ) := Nat.cast_pos.mpr (cell_pos hx)
  have hv := (h.hit x hx).1
  have sub : M ⊆ pool U q B D g L (A x) := by
    intro y hy
    obtain ⟨hy,e⟩ := mem_cell.mp hy
    obtain ⟨hw,b⟩ := h.hit y hy
    exact mem_pool.mpr (b.change p.plan hw hv le_rfl e)
  have tgt : M.card ≤ (cell V (q L) (q L (A x))).card := by
    refine card_le_card_of_injOn A ?_ (inj.mono (filter_subset _ _))
    intro y hy
    obtain ⟨hy,e⟩ := mem_cell.mp hy
    exact mem_cell.mpr ⟨(h.hit _ hy).1,e⟩
  have u := Real.log_le_log pos (Nat.cast_le.mpr (card_le_card sub))
  have w := Real.log_le_log pos (Nat.cast_le.mpr tgt)
  unfold bank localCredit credit
  unfold M at u w
  linarith only [u,w]

theorem Run.initial (h : Run U V T A q F B D v bad L g) (p : Cuts V q F L)
    (hu : U ⊆ P) (hv : V ⊆ P) :
    ∑ x ∈ T, bank U V T A q B D g 0 x ≤ 2*(P.card:ℝ) := by
  rcases T.eq_empty_or_nonempty with e|ne
  · rw [e,sum_empty]
    positivity
  have n : 0 < (T.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  obtain ⟨x,hx⟩ := ne
  have np : 0 < (P.card:ℝ) := Nat.cast_pos.mpr
    (card_pos.mpr ⟨A x,hv (h.hit x hx).1⟩)
  calc
    _ ≤ ∑ _x ∈ T, (2*Real.log ((P.card:ℝ)/T.card)) := by
      apply sum_le_sum
      intro y hy
      obtain ⟨w,a⟩ := h.hit y hy
      have e : cell T (q 0 ∘ A) (q 0 (A y)) = T := by
        ext z
        rw [mem_cell]
        exact ⟨And.left,fun hz => ⟨hz,p.plan.root _ (h.hit z hz).1 _ w⟩⟩
      have b : y ∈ pool U q B D g 0 (A y) := mem_pool.mpr (a.down (Nat.zero_le _))
      have ub := Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨y,b⟩) : (0:ℝ) < _)
        (Nat.cast_le.mpr (card_le_card ((show pool U q B D g 0 (A y) ⊆ U from
          filter_subset _ _).trans hu)))
      have vb : cell V (q 0) (q 0 (A y)) ⊆ P :=
        (show cell V (q 0) (q 0 (A y)) ⊆ V from filter_subset _ _).trans hv
      have vc := Real.log_le_log (Nat.cast_pos.mpr (cell_pos w) :
        (0:ℝ) < (cell V (q 0) (q 0 (A y))).card) (Nat.cast_le.mpr (card_le_card vb))
      unfold bank localCredit credit
      rw [e,Real.log_div np.ne' n.ne']
      linarith only [ub,vc]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have k := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (by positivity : 0 < (P.card:ℝ)/T.card)) n.le
      rw [mul_sub,mul_div_cancel₀ _ n.ne'] at k
      linarith only [k,n]

#print axioms Run.nonneg
#print axioms Run.initial
end Erdos657.Geometry.IslandForce.Bin
