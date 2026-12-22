import FluxDrop

/-!
# From local progress on class loads to uniform decay

Only loads reachable by comparison updates are tested. The allowed
update can change the gauge, so an error along a similarity direction
need not be detected by a comparison.
-/

noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {K : ℕ} {C η ε : ℝ}

def Progress (U : Finset ι) (D : Finset Λ) (d : ι → ι → Λ)
    (X : ι → Vec) (η ε : ℝ) : Prop :=
  ∀ r ∈ D, ∀ k H, Steps U d X (load U d X r) k H →
    ∃ G, Step U d X H G ∧
      (power U G ≤ η * (fiber U d r).card ∨
        power U G + ε * (fiber U d r).card / U.card ≤ power U H)

theorem progress_one (h : Progress U D d X η ε) (hn : U.Nonempty)
    (hx : Core.Normalized U R X) (pin : ∀ x ∈ U, Set.InjOn (d x) U)
    (symm : ∀ x ∈ U, ∀ y ∈ U, d x y = d y x)
    (he : 0 ≤ η) (enough : 32 * R^2 ≤ K * ε) {r : Λ} (hr : r ∈ D) :
    ∃ G, Steps U d X (load U d X r) (K*U.card) G ∧ power U G ≤ η * (fiber U d r).card := by
  let m := ((fiber U d r).card : ℝ)
  let δ := ε * m / U.card
  have b (k : ℕ) : ∃ G, Steps U d X (load U d X r) k G ∧
      (power U G ≤ η * m ∨ power U G + k * δ ≤ 32 * R^2 * m) := by
    induction k with
    | zero =>
      refine ⟨_,Steps.zero,Or.inr ?_⟩
      rw [Nat.cast_zero,zero_mul,add_zero]
      exact load_bound hx pin symm r
    | succ k ih =>
      obtain ⟨H,s,old⟩ := ih
      obtain ⟨G,step,a⟩ := h r hr k H s
      refine ⟨G,Steps.next s step,?_⟩
      rcases a with ok|drop
      · exact Or.inl ok
      rcases old with ok|long
      · obtain ⟨_,_,_,_,c,_,le⟩ := step
        exact Or.inl ((le_add_of_nonneg_right (sq_nonneg ‖c‖)).trans (le.trans ok))
      · change power U G + δ ≤ power U H at drop
        right
        rw [Nat.cast_succ]
        linarith only [long,drop]
  obtain ⟨G,s,hg⟩ := b (K*U.card)
  refine ⟨G,s,hg.elim id (fun a => ?_)⟩
  have t : ((K*U.card : ℕ) : ℝ) * δ = K * ε * m := by
    have hn' : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
    rw [Nat.cast_mul]
    unfold δ
    field_simp
  rw [t] at a
  have pm : 0 ≤ m := Nat.cast_nonneg _
  change power U G ≤ η * m
  linarith only [a,mul_le_mul_of_nonneg_right enough pm,mul_nonneg he pm]

theorem Progress.decay (h : Progress U D d X η ε) (hn : U.Nonempty)
    (hx : Core.Normalized U R X) (pin : ∀ x ∈ U, Set.InjOn (d x) U)
    (symm : ∀ x ∈ U, ∀ y ∈ U, d x y = d y x)
    (he : 0 ≤ η) (enough : 32 * R^2 ≤ K * ε) (size : (D.card : ℝ) ≤ C * U.card)
    (target : C * η ≤ κ/4) : Decay U D d X κ K := by
  choose! G s small using fun r hr => progress_one h hn hx pin symm he enough (r := r) hr
  refine ⟨G,s,?_⟩
  calc
    total U D d G ≤ ∑ _ ∈ D, η := by
      refine sum_le_sum fun r hr => ?_
      rcases (fiber U d r).eq_empty_or_nonempty with e|e
      · rw [e,card_empty,Nat.cast_zero,div_zero]; exact he
      exact (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr e))).mpr (small r hr)
    _ = D.card * η := by rw [sum_const,nsmul_eq_mul]
    _ ≤ C * U.card * η := mul_le_mul_of_nonneg_right size he
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right target (Nat.cast_nonneg U.card)]

#print axioms Progress.decay

end Erdos657.Velocity.Flux
