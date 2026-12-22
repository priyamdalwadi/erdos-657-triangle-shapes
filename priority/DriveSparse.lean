import DriveBlocks

/-!
# Unconditional decay for every small label class

Choose a number of blocks b using only the uniform row constants and
the requested accuracy. Whenever 4 M 5^b m ≤ n, a class of m ordered
edges admits the required error reduction within n comparison updates.
-/

noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}


theorem RowControl.rare_load (h : RowControl U d X M) (hx : Core.Normalized U R X)
    (pin : ∀ x ∈ U, Set.InjOn (d x) U) (symm : ∀ x ∈ U, ∀ y ∈ U, d x y = d y x)
    {b : ℕ} (pos : 0 < b) (enough : 320 * M^2 * R^2 ≤ b * η)
    {r : Λ} (small : 4 * M * 5^b * (fiber U d r).card ≤ U.card) :
    ∃ G, Steps U d X (load U d X r) U.card G ∧
      power U G ≤ η * (fiber U d r).card := by
  let m := (fiber U d r).card
  have init := load_bound hx pin symm r
  by_cases z : m = 0
  · change (fiber U d r).card = 0 at z
    refine ⟨_,Steps.pad h.nonempty Steps.zero (Nat.zero_le _),?_⟩
    simpa only [z,Nat.cast_zero,mul_zero] using init
  have limit : 2 * M * ((5^b*(2*m) : ℕ) : ℝ) ≤ U.card := by
    push_cast
    change 4 * M * 5^b * (m:ℝ) ≤ U.card at small
    linarith only [small]
  have sz : 5^b*(2*m) ≤ U.card := by
    have a : 1 ≤ 2 * M := by linarith only [h.large]
    exact (Nat.cast_le (α := ℝ)).mp ((le_mul_of_one_le_left (Nat.cast_nonneg _) a).trans limit)
  have pm : 0 < m := Nat.pos_of_ne_zero z
  obtain ⟨G,s,_,_,a⟩ := h.blocks (load_localized U d X r)
    (show 0 < 2*m by positivity) b limit
  refine ⟨G,s.pad h.nonempty sz,?_⟩
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr pos : 0 < (b:ℝ))
  linarith only [a,mul_le_mul_of_nonneg_left
    ((sub_le_self _ (power_nonneg U G)).trans init) (by positivity : 0 ≤ 10*M^2),
    mul_le_mul_of_nonneg_right enough (Nat.cast_nonneg (fiber U d r).card)]

theorem rare_cutoff (M R : ℝ) (hm : 1 ≤ M) (he : 0 < η) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {ι Λ : Type} {U : Finset ι} {d : ι → ι → Λ} {X : ι → Vec},
      RowControl U d X M → Core.Normalized U R X →
      (∀ x ∈ U, Set.InjOn (d x) U) → (∀ x ∈ U, ∀ y ∈ U, d x y = d y x) →
      ∀ r, ((fiber U d r).card : ℝ) ≤ θ * U.card →
      ∃ G, Steps U d X (load U d X r) U.card G ∧
        power U G ≤ η * (fiber U d r).card := by
  obtain ⟨b,hb⟩ := exists_nat_gt (320*M^2*R^2 / η)
  have pm := zero_lt_one.trans_le hm
  have pb : 0 < b := Nat.cast_pos.mp ((by positivity : 0 ≤ 320*M^2*R^2/η).trans_lt hb)
  refine ⟨1/(4*M*5^b),by positivity,?_⟩
  intro ι Λ U d X h hx pin symm r small
  apply h.rare_load hx pin symm pb ((div_lt_iff₀ he).mp hb).le
  rw [div_mul_eq_mul_div,one_mul] at small
  exact (le_div_iff₀' (by positivity)).mp small

#print axioms rare_cutoff

end Erdos657.Velocity.Flux
