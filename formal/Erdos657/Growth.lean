import Erdos657.Scale
import Erdos657.Bsg

/-!
An explicit loss allowance for the progression-free difference estimate.
Everything in the final comparison is an integer inequality.
-/
namespace Erdos657.Lower
open Finset
open scoped Pointwise

def DifferenceGrowth : Prop :=
  ∀ r : ℕ, 500 ≤ r → ∀ K : Subfield ℝ, ∀ V : Finset (Plane K),
    2 ^ (r^100) ≤ V.card → NoProgression V →
      2^r * V.card^4 ≤ 2^40 * (V - V).card^4

def EnergySubset : Prop :=
  ∀ K : Subfield ℝ, ∀ U : Finset (Plane K), ∀ A : ℕ, U.Nonempty → 0 < A →
    U.card^3 ≤ A * addEnergy U U →
      ∃ V ⊆ U, U.card ≤ (8*A) * V.card ∧ (V - V).card ≤ (8*A)^9 * U.card

theorem extract_energy : EnergySubset := by
  intro K U A hU ha h
  have hc : (U.card : ℝ)^3 ≤ (A : ℝ) * addEnergy U U := by exact_mod_cast h
  obtain ⟨V, hv, hsize, hdiff⟩ := bsg hU (by exact_mod_cast ha : 0 < (A : ℝ)) hc
  exact ⟨V,hv,by exact_mod_cast hsize,by exact_mod_cast hdiff⟩

theorem dyadic_of_growth (growth : DifferenceGrowth) (extract : EnergySubset) : DyadicEnergy := by
  refine ⟨256,500,?_⟩
  intro r hr K U hn hp
  have hU : U.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) hn)
  by_contra! he
  obtain ⟨V,hsub,hv,hd⟩ := extract K U (2^r) hU (by positivity) he.le
  have step : 8 * 2 ^ r = (2 : ℕ) ^ (r + 3) := by rw [pow_add, mul_comm]; rfl
  rw [step] at hv hd
  let m := (128*r)^100
  have hm : m + (r+3) ≤ (256*r)^100 := by
    have hm₁ : 128*r ≤ m := Nat.le_self_pow (by decide) _
    have hm₂ : 2 * m ≤ (256*r)^100 := by
      rw [show 256*r = 2*(128*r) by omega, mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
    omega
  have hV : 2 ^ m ≤ V.card := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℕ)^(r+3))
    rw [← pow_add, add_comm]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hm).trans (hn.trans hv)
  have small : (V - V).card ≤ 2 ^ ((r+3)*10) * V.card := by
    refine hd.trans ((Nat.mul_le_mul_left _ hv).trans_eq ?_)
    rw [← mul_assoc, ← pow_succ, ← pow_mul]
  have big := growth (128*r) (by omega) K V hV
    (fun _ hx _ hy _ hz h => hp _ (hsub hx) _ (hsub hy) _ (hsub hz) h)
  have hsmall := big.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 4))
  rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add] at hsmall
  have hVpos : 0 < V.card := lt_of_lt_of_le (by positivity) hV
  have hpow := Nat.le_of_mul_le_mul_right hsmall (pow_pos hVpos _)
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (show 40 + (r+3)*10*4 < 128*r by omega))) hpow

theorem progression_of_growth (growth : DifferenceGrowth) :
    ProgressionEnergy :=
  progression_of_dyadic (dyadic_of_growth growth extract_energy)

end Erdos657.Lower
