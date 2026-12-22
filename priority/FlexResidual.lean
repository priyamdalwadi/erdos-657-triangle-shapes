import FlexErrors
import FlexNet

/-!
# Packing arbitrary comparison arrays on a proper set
-/

noncomputable section
namespace Erdos657.Geometry.Arrays
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {K : Subfield ℝ} {U : Finset (Plane K)} {I : Finset (Plane K → Vec)}
  {E : Finset (PairSite K)} {C N : ℕ} {R ε ρ : ℝ}

private theorem mass_weaken {ι J : Type} {a : J → ι → ℂ} {U : Finset ι}
    {I : Finset J} {ε δ : ℝ} (h : mass U I a ≤ ε * I.card * (U.card : ℝ)^2)
    (he : ε ≤ δ) : mass U I a ≤ δ * I.card * (U.card : ℝ)^2 :=
  h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (Nat.cast_nonneg _)) (sq_nonneg _))


set_option maxHeartbeats 900000 in
theorem array_residual (h : FailureBound) : Residual := by
  intro C R η hR he
  have rp : 0 < R := by linarith
  have hL : 0 < cutoff R η := by unfold cutoff; positivity
  have hh : 0 < height R η := by unfold height; positivity
  have hl : 0 < fraction R η := by unfold fraction; positivity
  have hc : 0 < tol η := by unfold tol; positivity
  let β := (fraction R η)^2 / (3*C+1)
  have hβ : 0 < β := by unfold β; positivity
  have gap : 3*(C:ℝ)*β < (fraction R η)^2 := by
    unfold β
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨H,δ,hδ,n₀,few⟩ := h C R η β hR he hβ
  obtain ⟨ξ,hξ,n₁,count⟩ := marked_count C H hh hc hβ
  obtain ⟨n₂,hn₂⟩ := exists_nat_gt (400*(2*R)^4/η^2)
  let ε := min δ (min (ξ/cutoff R η) (0.01*η^2/(16*R^2)))
  have hε : 0 < ε := by unfold ε; positivity
  have ed : ε ≤ δ := min_le_left _ _
  have ex : cutoff R η * ε ≤ ξ :=
    (le_div_iff₀' hL).mp ((min_le_right _ _).trans (min_le_left _ _))
  have ee : 16*R^2*ε ≤ 0.01*η^2 :=
    (le_div_iff₀' (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε,hε,max n₀ (max n₁ (n₂+1)),?_⟩
  intro K U hn hp hd I hN sel ma mb
  rcases I.eq_empty_or_nonempty with hI|hi
  · simp [Packing.mixed,hI]
  by_contra! high
  obtain ⟨hn₀,hmax⟩ := max_le_iff.mp hn
  obtain ⟨hn₁,hn₂'⟩ := max_le_iff.mp hmax
  have hU : U.Nonempty := card_pos.mp (by omega)
  have size : 400*(2*R)^4 ≤ η^2*U.card := by
    have h₂ : n₂ ≤ U.card := by omega
    exact (div_le_iff₀' (by positivity)).mp (hn₂.le.trans (Nat.cast_le.mpr h₂))
  have inj : Function.Injective (id : Plane K → Plane K) := Function.injective_id
  obtain ⟨t,ht,ht',ht'',h₁,h₂,h₃,E,mark,symmetry,large⟩ := dense_marked hU hi inj hR he
    (fun X hx => (hN X hx).1.2.2.1) (fun X hx => (hN X hx).1.2.2.2.1)
    (fun X hx i hi => ((hN X hx).1.2.2.2.2 i hi).1)
    (fun X hx i hi => ((hN X hx).1.2.2.2.2 i hi).2)
    size ee ma mb high.le
  have failure := few K U hn₀ hU hp hd I hi hN (sel.mono ed)
    (mass_weaken ma ed) (mass_weaken mb ed) t ht ht' ht'' E mark symmetry
  have small := count _ _ hn₁ hp hd (Plane K) U id le_rfl (fun _ hx => hx) inj
    _ I hi _ _ (h₁.mono ex) (h₂.mono ex) _ h₃ E mark failure
  have sq := pow_le_pow_left₀ (by positivity) large 2
  have hn' : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hU)
  linarith only [sq,small,mul_lt_mul_of_pos_right gap (by positivity : 0 < (U.card : ℝ)^4)]

theorem array_packing : ArrayPacking :=
  packing_from_residual (array_residual (failure_bound (rejections tails)))

#print axioms array_packing

end Erdos657.Geometry.Arrays
