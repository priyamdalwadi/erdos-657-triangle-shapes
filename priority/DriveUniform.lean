import DriveSample

/-!
# A fixed list of probes controlling all quadratic readouts
-/

noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}

variable {A : Λ → ι → ℂ} {b : ℝ}

private theorem discrepancy (hd : D.Nonempty) (bound : ∀ r ∈ D, sizeSq U (A r) ≤ b)
    (k : ℕ) :
    ∃ S ⊆ D, S.card ≤ k ∧ ∃ H : ι → ℂ,
      sizeSq U H ≤ k * (4 * (D.card : ℝ)^2 * b) ∧
      ∀ (z : ι → ℂ) (t : ℝ), (∀ r ∈ S, (dot U (A r) z).re ≤ t) →
        k * ((∑ r ∈ D, (dot U (A r) z).re) - D.card * t) ≤ (dot U H z).re := by
  induction k with
  | zero =>
    exact ⟨∅,empty_subset _,le_rfl,0,by simp [sizeSq],by simp [dot]⟩
  | succ k ih =>
    obtain ⟨S,hS,c,H,hH,test⟩ := ih
    obtain ⟨r,hr,a⟩ := choose_balanced hd bound H
    refine ⟨insert r S,insert_subset hr hS,(card_insert_le _ _).trans (Nat.succ_le_succ c),
      _,a.trans ?_,?_⟩
    · rw [Nat.cast_succ]
      linarith only [hH]
    intro z t h
    have hz := test z t fun i hi => h i (mem_insert_of_mem hi)
    have r' := h _ (mem_insert_self _ _)
    have eq : dot U (H + ((∑ s ∈ D, A s) - (D.card : ℂ) • A r)) z =
        dot U H z + ((∑ s ∈ D, dot U (A s) z) - (D.card : ℂ) * dot U (A r) z) := by
      simp only [dot,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
        sub_mul,add_mul,sum_mul,sum_sub_distrib,sum_add_distrib,mul_assoc,← mul_sum]
      rw [sum_comm (s := U) (t := D)]
    rw [eq,Complex.add_re,Complex.sub_re,Complex.re_sum,← Complex.ofReal_natCast,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Nat.cast_succ]
    linarith only [hz,mul_le_mul_of_nonneg_left r' (Nat.cast_nonneg D.card)]

theorem sample_uniform {C n ε : ℝ} (_hc : 0 ≤ C) (_hn : 0 ≤ n) (hb : 0 ≤ b)
    (he : 0 < ε) (size : (D.card : ℝ) ≤ C*n) (bound : ∀ r ∈ D, sizeSq U (A r) ≤ b)
    (k : ℕ) (pos : 0 < k) (enough : 4*C^2*b ≤ k * ε^2) :
    ∃ S ⊆ D, S.card ≤ k ∧ ∀ (z : ι → ℂ) (t : ℝ), sizeSq U z ≤ n^2 →
      (∀ r ∈ S, (dot U (A r) z).re ≤ t) →
      (∑ r ∈ D, (dot U (A r) z).re) ≤ D.card * t + ε*n^2 := by
  rcases D.eq_empty_or_nonempty with e|hd
  · subst D
    exact ⟨∅,empty_subset _,Nat.zero_le _,fun z t _ _ => by simp; positivity⟩
  obtain ⟨S,sub,c,H,hH,test⟩ := discrepancy hd bound k
  refine ⟨S,sub,c,?_⟩
  intro z t hz h
  have hh : 0 ≤ sizeSq U H := sum_nonneg fun _ _ => sq_nonneg _
  have a : (dot U H z).re ≤ k * (ε*n^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (dot_sq_bound U H z).trans ?_
    calc
      _ ≤ sizeSq U H * n^2 := mul_le_mul_of_nonneg_left hz hh
      _ ≤ (k:ℝ) * (4 * (C*n)^2 * b) * n^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact hH.trans (by gcongr)
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_right enough (by positivity : 0 ≤ (k:ℝ)*n^4)]
  have p : 0 < (k:ℝ) := Nat.cast_pos.mpr pos
  linarith only [le_of_mul_le_mul_left ((test z t h).trans a) p]

#print axioms sample_uniform

end Erdos657.Velocity.Flux
