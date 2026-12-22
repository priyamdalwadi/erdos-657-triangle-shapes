import FluxPeel

/-!
# A weighted energy decay test without any unknown velocities

Start one load at each label class. A reduction of the weighted
total energy in linearly many local steps per class forces a
uniform lower bound on the defect of each normalized mode.
-/

noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {K : ℕ} {C : ℝ}

def total (U : Finset ι) (D : Finset Λ) (d : ι → ι → Λ) (H : Λ → ι → Vec) :=
  ∑ r ∈ D, power U (H r) / (fiber U d r).card

def Decay (U : Finset ι) (D : Finset Λ) (d : ι → ι → Λ)
    (X : ι → Vec) (κ : ℝ) (K : ℕ) : Prop :=
  ∃ G : Λ → ι → Vec,
    (∀ r ∈ D, Steps U d X (load U d X r) (K*U.card) (G r)) ∧
    total U D d G ≤ κ/4 * U.card

theorem load_bound (hx : Core.Normalized U R X)
    (pin : ∀ x ∈ U, Set.InjOn (d x) U) (symm : ∀ x ∈ U, ∀ y ∈ U, d x y = d y x)
    (r : Λ) : power U (load U d X r) ≤ 32 * R^2 * (fiber U d r).card := by
  let H := load U d X r
  let W := fun x => (conj (H x).1,conj (H x).2)
  have eq : classSum U d r X W = (power U H : ℂ) := by
    rw [← eval_load]
    change eval U H W = _
    simp only [eval,W,power,energy,Complex.ofReal_sum,Complex.ofReal_add,
      Complex.sq_norm,Complex.mul_conj]
  have b := classSum_bound hx pin symm r W
  rw [eq,Complex.norm_real,Real.norm_eq_abs,sq_abs] at b
  have p : (∑ x ∈ U, energy (W x)) = power U H := by
    simp only [power,W,energy,RCLike.norm_conj]
  rw [p,sq] at b
  change power U H ≤ _
  rcases (power_nonneg U H).lt_or_eq with a | a
  · exact le_of_mul_le_mul_right b a
  · rw [← a]
    positivity

theorem total_bound (hx : Core.Normalized U R X)
    (pin : ∀ x ∈ U, Set.InjOn (d x) U) (symm : ∀ x ∈ U, ∀ y ∈ U, d x y = d y x)
    (D : Finset Λ) : total U D d (load U d X) ≤ D.card * (32 * R^2) := by
  rw [total,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun r _ => ?_
  rcases (fiber U d r).eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero,div_zero]
    positivity
  exact (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr h))).mpr (load_bound hx pin symm r)

theorem Decay.bound (h : Decay U D d X κ K) (hn : U.Nonempty) (hv : Centered U V)
    (ho : Orthogonal U X V) (one : meanEnergy U V = 1) (sv : Defect U d X V τ) :
    projectedEnergy U D d X V ≤ 2 * U.card * (κ/4 * U.card) +
      2 * τ^2 * ((K*U.card : ℕ) : ℝ) * total U D d (load U d X) := by
  obtain ⟨G,s,hg⟩ := h
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hg (by positivity :
    0 ≤ 2 * (U.card : ℝ))) le_rfl)
  rw [projectedEnergy,total,total,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,← eval_load]
  exact div_le_div_of_nonneg_right ((s r hr).bound hn hv ho one sv) (by positivity)

theorem Decay.gap (h : Decay U D d X κ K) (hn : U.Nonempty)
    (labels : ∀ x ∈ U, ∀ y ∈ U, d x y ∈ D)
    (pin : ∀ x ∈ U, Set.InjOn (d x) U) (symm : ∀ x ∈ U, ∀ y ∈ U, d x y = d y x)
    (size : (D.card : ℝ) ≤ C * U.card) (hx : Core.Normalized U R X)
    (hk : 0 < κ) (hc : Coercive U U X κ)
    (hv : Centered U V) (ho : Orthogonal U X V) (one : meanEnergy U V = 1)
    (small : τ^2 * (64*K*C*R^2+1) ≤ κ) : ¬ Defect U d X V τ := by
  intro sv
  have n : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
  have lo := variation_coercive (X := X) ⟨hx.1,hx.2.1⟩ hv hc ho.2
  rw [(div_eq_one_iff_eq n.ne').mp one] at lo
  have hi := h.bound hn hv ho one sv
  rw [Nat.cast_mul] at hi
  have mid := energy_le_projected labels sv
  have b := (total_bound hx pin symm D).trans
    (mul_le_mul_of_nonneg_right size (by positivity))
  have gap : 0 < κ * (U.card : ℝ)^2 := by positivity
  linarith only [lo,hi,mid,gap,
    mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2 * τ^2 * ((K:ℝ)*U.card)),
    mul_le_mul_of_nonneg_right small (sq_nonneg (U.card : ℝ)),
    mul_nonneg (sq_nonneg τ) (sq_nonneg (U.card : ℝ))]

#print axioms load_bound
#print axioms Decay.gap

end Erdos657.Velocity.Flux
