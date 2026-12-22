import DriveRows

/-!
# It suffices to reduce the loads of rich classes

All classes of size below a fixed fraction of the chart are handled
uniformly by sparse descent. They take at most one further block of
length equal to the chart size.
-/

noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}

variable {θ C : ℝ} {K : ℕ}

def largeLabels (U : Finset ι) (D : Finset Λ) (d : ι → ι → Λ) (θ : ℝ) :=
  D.filter fun r => θ * U.card < (fiber U d r).card

theorem assemble_decay (hn : U.Nonempty) (size : (D.card : ℝ) ≤ C * U.card)
    (he : 0 ≤ η) (cost : C * η ≤ κ/8)
    (rare : ∀ r, ((fiber U d r).card : ℝ) ≤ θ * U.card →
      ∃ G, Steps U d X (load U d X r) U.card G ∧ power U G ≤ η * (fiber U d r).card)
    (rich : Decay U (largeLabels U D d θ) d X (κ/2) K) :
    Decay U D d X κ (K+1) := by
  obtain ⟨G,steps,hg⟩ := rich
  choose! A s a using rare
  let L := largeLabels U D d θ
  let Y := fun r => if r ∈ L then G r else A r
  have low (r : Λ) (hr : r ∈ D) (nr : r ∉ L) : ((fiber U d r).card : ℝ) ≤ θ * U.card :=
    le_of_not_gt fun gt => nr (mem_filter.mpr ⟨hr,gt⟩)
  refine ⟨Y,?_,?_⟩
  · intro r hr
    unfold Y
    by_cases h : r ∈ L
    · rw [ite_eq_left h]
      exact (steps r h).pad hn (Nat.mul_le_mul_right _ (Nat.le_succ K))
    rw [ite_eq_right h]
    exact (s r (low r hr h)).pad hn (by rw [add_mul,one_mul]; omega)
  have b : total U D d Y ≤ ∑ r ∈ D,
      ((if r ∈ L then power U (G r) / (fiber U d r).card else 0) + η) := by
    refine sum_le_sum fun r hr => ?_
    by_cases h : r ∈ L
    · simp only [Y,ite_eq_left h]
      exact le_add_of_nonneg_right he
    simp only [Y,ite_eq_right h,zero_add]
    rcases (fiber U d r).eq_empty_or_nonempty with e|e
    · rw [e,card_empty,Nat.cast_zero,div_zero]; exact he
    exact (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr e))).mpr (a r (low r hr h))
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at b
  have eq : D.filter (fun r => r ∈ L) = L := by
    ext r
    simp [L,largeLabels]
  rw [eq] at b
  change total U D d Y ≤ total U L d G + D.card * η at b
  change total U L d G ≤ _ at hg
  linarith only [b,hg,mul_le_mul_of_nonneg_right size he,
    mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg U.card)]

#print axioms assemble_decay

end Erdos657.Velocity.Flux
