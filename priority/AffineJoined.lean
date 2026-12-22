import AffinePin
import SpanJoined
import FluxTest
import GridAnchor
import IsleProjection

/-!
# Alternative sufficient conditions for the unrestricted planar result

The pin condition asks only for one row, one common scale and a positive
fraction of that row's rich entries. It still needs a proof. The second
conditional result records the local progress test for rigidity.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for key in [`Nr.Cr.DF.s, `Nr.Cr.ke.x, `check_planar, `Minimum657.erdos_davies_657,
      `Minimum657.Scope.core_via_prior, `Minimum657.Scope.many_via_prior] do
    if env.contains key then throwError "Unexpected full solution dependency {key}"
  logInfo "The earlier planar result and its two derived implications are absent."

namespace Erdos657.Finite
open Erdos657.Lower.LocalSites

open Erdos657.Core Reduction Shapes Selection

def PinInput : Prop :=
  ∀ C : ℕ, ∃ b A n : ℕ, ∀ P : Finset Point, n ≤ P.card → Proper P →
    (distances P).card ≤ C*P.card →
    ∀ G ⊆ P, 7*P.card ≤ 8*G.card → RichRows d (cutoff C P.card) G →
    ∃ o ∈ G, ∃ J ⊆ G, P.card ≤ A*J.card ∧
      (∀ y ∈ J, cutoff C P.card ≤ (edges d G (d o y)).card) ∧
      ∃ K : Subfield ℝ, DegreeAtMost K b ∧ ∃ r : ℝ, r ≠ 0 ∧ ∀ y ∈ J, r*d o y ∈ K

theorem planar_from_pin (pin : PinInput) : PlanarDivergence := by
  intro C
  let D := 128*(C+1)
  obtain ⟨b,A,n,h⟩ := pin C
  obtain ⟨m,test⟩ := Affine.pin_field C b A (2*D)
  refine ⟨n+m+16+D,?_⟩
  intro P hn hp
  by_contra! hd
  obtain ⟨G,sub,hg,rich⟩ := Core.select (by omega) hp hd
  obtain ⟨o,ho,J,sj,sz,fr,K,hk,r,hr,hf⟩ := h P (by omega) hp hd G sub hg rich
  apply (test P (by omega) hp G sub o (sub ho) J (sj.trans sub) sz _ K hk r hr hf).not_ge hd
  intro y hy
  have hv : 0 < D := by unfold D; positivity
  have q : 1 ≤ P.card / D := (Nat.le_div_iff_mul_le hv).mpr (by simp; omega)
  have up := Nat.mod_lt P.card hv
  have tot := Nat.mod_add_div P.card D
  have base : D ≤ D*(P.card / D) := by simpa using Nat.mul_le_mul_left D q
  have lo : P.card / D ≤ (edges d G (d o y)).card := fr y hy
  rw [mul_assoc]
  have := Nat.mul_le_mul_left D lo
  omega

theorem minimum_from_pin (pin : PinInput) :
    Filter.Tendsto (fun n : ℕ => (Minimum657.D n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop := by
  obtain ⟨f,_,hf,h⟩ := Euclidean.multiplier_of_divergence
    (Euclidean.of_cartesian (planar_from_pin pin))
  refine Minimum657.minimum_limit ⟨f,hf,?_⟩
  rintro _ P rfl hp
  rw [mul_comm]
  exact h P hp

theorem minimum_from_progress
    (graph : Geometry.Tube.RestrictedExclusion)
    (vel : Velocity.Flux.LocalProgress) :
    Filter.Tendsto (fun n : ℕ => (Minimum657.D n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop :=
  minimum_from_four Geometry.packing
    (Charts.regular_of_incidence Geometry.small_incidence (Geometry.Tube.graph_of_restricted graph))
    (Velocity.Flux.velocity_of_progress vel) places

#check minimum_from_pin
#print axioms minimum_from_pin
#check minimum_from_progress
#print axioms minimum_from_progress
#check Affine.affine_field
#print axioms Affine.affine_field
#check Affine.dense_field
#print axioms Affine.dense_field
#check Affine.pin_field
#print axioms Affine.pin_field

end Erdos657.Finite
