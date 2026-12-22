import TwoJoined

/-!
# Uniform divergence in number fields of bounded degree

The field may vary with the finite set. No regular-chart or velocity
hypothesis is used. This is the consequence of the triangle count alone.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for key in [`Nr.Cr.DF.s, `Nr.Cr.ke.x, `check_planar, `Minimum657.erdos_davies_657,
      `Minimum657.Scope.core_via_prior, `Minimum657.Scope.many_via_prior] do
    if env.contains key then throwError "Unexpected full solution dependency {key}"
  logInfo "The earlier planar result and its two derived implications are absent."


namespace Erdos657.Finite
open Erdos657.Reduction Erdos657.Shapes

theorem bounded_field (C b : ℕ) :
    ∃ n₀ : ℕ, ∀ K : Subfield ℝ, DegreeAtMost K b →
      ∀ P : Finset (K × K), n₀ ≤ P.card → Proper P → C * P.card < (distances P).card := by
  obtain ⟨B,uniform⟩ := Arithmetic.square_uniformity b
  obtain ⟨m,shape⟩ := many_shapes C b
  refine ⟨m + ((24^3 + 64*B)*C^8)^10 + 1,?_⟩
  intro K hk P hn hp
  by_contra! hd
  have size := field_size_cap (uniform K hk) P hd (shape K hk P (by omega) hp hd)
  omega

/-- A retained fraction depending on C suffices. The retained set only
needs to preserve properness and not increase the distance count. -/
def PositiveCore : Prop :=
  ∀ C : ℕ, ∃ b M n₀ : ℕ, ∀ P : Finset (ℝ × ℝ), n₀ ≤ P.card → Proper P →
    (distances P).card ≤ C * P.card →
    ∃ K : Subfield ℝ, DegreeAtMost K b ∧ ∃ R : Finset (K × K),
      Proper R ∧ P.card ≤ M * R.card ∧ (distances R).card ≤ (distances P).card

theorem planar_from_positive (h : PositiveCore) : PlanarDivergence := by
  intro C
  obtain ⟨b,M,n,hcore⟩ := h C
  obtain ⟨l,large⟩ := bounded_field (C*M) b
  refine ⟨n + M*l + 1,?_⟩
  intro P hn hp
  by_contra! hd
  obtain ⟨K,hk,R,hr,sz,dist⟩ := hcore P (by omega) hp hd
  have pos : 0 < M := Nat.pos_of_mul_pos_right ((show 0 < P.card by omega).trans_le sz)
  have enough := Nat.le_of_mul_le_mul_left ((show M*l ≤ P.card by omega).trans sz) pos
  apply (large K hk R enough hr).not_ge
  rw [mul_assoc]
  exact dist.trans (hd.trans (Nat.mul_le_mul_left _ sz))

#check bounded_field
#print axioms bounded_field
#print axioms planar_from_positive
end Erdos657.Finite
