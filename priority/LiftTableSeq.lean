import LiftTableField

/-!
# Products of fields with a fixed table

A family of fields of unbounded characteristics has a product ring
of characteristic zero. A difference which is distinct at every
coordinate is a unit in the product. Its image stays nonzero when we
pass to a field. Polynomial identities pass through the same map.
-/
noncomputable section
namespace Erdos657.Geometry.Arrays.Table
open Finset
open scoped Classical

variable {ι : Type}

def Equalities {A : Type} (x : ι → A) (a b : ι) : Prop := x a = x b

theorem sequence_lift [Finite ι] (F : ℕ → Type) [∀ n, Field (F n)] (x : ∀ n, ι → F n)
    (hchar : ∀ n : ℕ, n < ringChar (F n))
    (heq : ∀ m n, Equalities (x m) = Equalities (x n))
    (hrel : ∀ m n, Relations (x m) = Relations (x n)) :
    ∃ y : ι → ℂ, (∀ n a b, x n a ≠ x n b → y a ≠ y b) ∧
      ∀ n a b c d e f g h, Relations (x n) a b c d e f g h → Relations y a b c d e f g h := by
  let A := ∀ n : ℕ, F n
  have charA : CharZero A := by
    apply charZero_of_inj_zero
    intro n hz
    by_contra hn
    have h : (n : F n) = 0 := by
      have w := congrFun hz n
      rwa [Pi.natCast_apply, Pi.zero_apply] at w
    exact (hchar n).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ((ringChar.spec _ _).mp h))
  obtain ⟨E, fld, hE, ⟨φ⟩⟩ := field_image A
  let a (i : ι) : A := fun n => x n i
  obtain ⟨y,hy₁,hy₂⟩ := specialize (fun i => φ (a i))
  refine ⟨y, ?_, ?_⟩
  · intro n i j hne
    apply hy₁
    have unit : (a i - a j) * (fun m => (x m i - x m j)⁻¹) = (1 : A) := by
      funext m
      change (x m i - x m j) * (x m i - x m j)⁻¹ = 1
      apply mul_inv_cancel₀
      refine sub_ne_zero.mpr fun h => hne ?_
      change Equalities (x n) i j
      rw [heq n m]
      exact h
    have h := congrArg φ unit
    rw [map_mul, map_sub, map_one] at h
    intro e
    simp only [e, sub_self, zero_mul] at h
    exact zero_ne_one h
  intro n i j k l p q r s h
  apply hy₂
  have orig : Relations a i j k l p q r s := by
    unfold Relations
    funext m
    change Relations (x m) i j k l p q r s
    rw [hrel m n]
    exact h
  unfold Relations at orig ⊢
  simpa only [map_mul, map_sub] using congrArg φ orig

theorem rescale [Fintype ι] (x : ι → ℂ) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ y : ι → ℂ, (∀ i, ‖y i‖ ≤ 1) ∧
      (∀ i j, x i ≠ x j → μ ≤ ‖y i - y j‖) ∧
      ∀ a b c d e f g h, Relations x a b c d e f g h → Relations y a b c d e f g h := by
  let S := ∑ i, ‖x i‖
  let M := S + 1
  have hM : 0 < M := by unfold M S; positivity
  let T := (univ : Finset (ι × ι)).filter fun p => x p.1 ≠ x p.2
  let D := insert (1 : ℝ) (T.image fun p => ‖x p.1 - x p.2‖)
  have hd : D.Nonempty := ⟨1,mem_insert_self _ _⟩
  have pos : 0 < D.min' hd := by
    rcases mem_insert.mp (min'_mem D hd) with h|h
    · exact zero_lt_one.trans_eq h.symm
    obtain ⟨p,hp,he⟩ := mem_image.mp h
    exact (norm_pos_iff.mpr (sub_ne_zero.mpr (mem_filter.mp hp).2)).trans_eq he
  refine ⟨D.min' hd / M, div_pos pos hM, fun i => x i / (M : ℂ), ?_, ?_, ?_⟩
  · intro i
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le, div_le_one hM]
    have h : ‖x i‖ ≤ S := single_le_sum (f := fun j => ‖x j‖)
      (fun j _ => norm_nonneg _) (mem_univ i)
    exact h.trans (le_add_of_nonneg_right zero_le_one)
  · intro i j hn
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le]
    apply div_le_div_of_nonneg_right _ hM.le
    exact min'_le D _ (mem_insert_of_mem (mem_image.mpr
      ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hn⟩,rfl⟩))
  intro a b c d e f g h rel
  unfold Relations at rel ⊢
  simp only [← sub_div, div_mul_div_comm, rel]

end Erdos657.Geometry.Arrays.Table
