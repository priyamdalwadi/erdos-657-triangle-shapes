import RichDense
import Erdos657.ChartsExtension

/-!
# Uniform packing from a count of failed comparisons

The remaining condition bounds the comparisons failing in both target
orders. It uses only normalized arrays from embeddings, with a positive
allowance in each diagonal weight.
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Core Erdos657.Derivative
open scoped Classical

/-- For small residual Gram masses, only a small proportion on the n³ scale
can fail in both orders among the marked equal-length comparisons.
The threshold H and the precision ε must work uniformly in the population. -/
def FewFailures : Prop :=
  ∀ C : ℕ, ∀ R η β : ℝ, 1 ≤ R → 0 < η → 0 < β →
  ∃ H : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ P : Finset Point, n₀ ≤ P.card →
    Proper P → (distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card → ∀ o e : G, e ≠ o →
    ∀ U : Finset G, 8 * Uᶜ.card < G.card →
    ∀ I : Finset (G → Vec), I.Nonempty →
    (∀ X ∈ I, Admits (array o e) U R X) →
    mass U I (noise I first) ≤ ε * I.card * (U.card : ℝ)^2 →
    mass U I (noise I second) ≤ ε * I.card * (U.card : ℝ)^2 →
    ∀ t : ℝ, 0 < t → t ≤ cutoff R η → t⁻¹ ≤ cutoff R η →
    let u := stretch t (noise I first)
    let v := stretch t⁻¹ (noise I second)
    let D := adjusted I u v (allowance (height R η) η)
    let X := sites (array o e)
    ∀ E, Marked U X I u v D (tol η) E → (∀ e ∈ E, e.swap ∈ E) →
      ((failures U X I u v D (tol η) E H).card : ℝ) ≤ β * G.card^3

private theorem count_conflict {n m l q b C : ℝ} (hn : 0 < n) (hl : 0 < l)
    (hm : n ≤ 2*m) (hs : l * m^2 ≤ q) (hu : q^2 ≤ 3*C*b*n^4)
    (hb : 48*C*b < l^2) : False := by
  have h : l*n^2 ≤ 4*q := by
    have s := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hm 2) hl.le
    linarith only [s,hs]
  have sq := pow_le_pow_left₀ (by positivity) h 2
  linarith only [sq,hu,mul_lt_mul_of_pos_right hb (by positivity : 0 < n^4)]

private theorem threshold_exists (C l : ℝ) (hc : 0 ≤ C) (hl : 0 < l) :
    ∃ b : ℝ, 0 < b ∧ 48*C*b < l^2 := by
  refine ⟨l^2/(48*C+1),by positivity,?_⟩
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  nlinarith

private theorem mass_weaken {ι J : Type} {a : J → ι → ℂ} {U : Finset ι}
    {I : Finset J} {ε δ : ℝ} (h : mass U I a ≤ ε * I.card * (U.card : ℝ)^2)
    (he : ε ≤ δ) : mass U I a ≤ δ * I.card * (U.card : ℝ)^2 :=
  h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (Nat.cast_nonneg _)) (sq_nonneg _))


set_option maxHeartbeats 900000 in
theorem residual_of_failures (h : FewFailures) : ResidualBound := by
  intro C r η hr he
  let R := r + 1
  have rp : 0 < R := by unfold R; positivity
  have hR : 1 ≤ R := by unfold R; linarith
  have hL : 0 < cutoff R η := by unfold cutoff; positivity
  have hh : 0 < height R η := by unfold height; positivity
  have hl : 0 < fraction R η := by unfold fraction; positivity
  have hc : 0 < tol η := by unfold tol; positivity
  obtain ⟨β,hβ,gap⟩ := threshold_exists (↑(2*C : ℕ)) _ (Nat.cast_nonneg _) hl
  obtain ⟨H,δ,hδ,n₀,few⟩ := h C R η β hR he hβ
  obtain ⟨ξ,hξ,n₁,count⟩ := marked_count (2*C) H hh hc hβ
  obtain ⟨n₂,hn₂⟩ := exists_nat_gt (400*(2*R)^4/η^2)
  let ε := min δ (min (ξ/cutoff R η) (0.01*η^2/(16*R^2)))
  have hε : 0 < ε := by unfold ε; positivity
  have ed : ε ≤ δ := min_le_left _ _
  have ex : cutoff R η * ε ≤ ξ :=
    (le_div_iff₀' hL).mp ((min_le_right _ _).trans (min_le_left _ _))
  have ee : 16*R^2*ε ≤ 0.01*η^2 :=
    (le_div_iff₀' (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε,hε,max n₀ (max (2*n₁) (4*n₂)),?_⟩
  intro P hn hp hd G hg hg' o e ho U hu I ha ma mb
  rcases I.eq_empty_or_nonempty with hI|hi
  · simp [Packing.mixed,hI]
  by_contra! high
  obtain ⟨hn₀,hmax⟩ := max_le_iff.mp hn
  obtain ⟨hn₁,hn₂'⟩ := max_le_iff.mp hmax
  have uu := hu
  rw [card_compl,Fintype.card_coe] at uu
  have le : U.card ≤ G.card := by simpa only [Fintype.card_coe] using card_le_univ U
  have ug : G.card ≤ 2*U.card := by omega
  have pg : P.card ≤ 2*G.card := by omega
  have hU : U.Nonempty := card_pos.mp (by omega)
  have size : 400*(2*R)^4 ≤ η^2*U.card := by
    have h₂ : n₂ ≤ U.card := by omega
    exact (div_le_iff₀' (by positivity)).mp (hn₂.le.trans (Nat.cast_le.mpr h₂))
  have hN : ∀ X ∈ I, Admits (array o e) U R X := by
    intro X hx
    obtain ⟨⟨h1,h2,h3,h4,h5⟩,h6⟩ := ha X hx
    have er : r ≤ R := by unfold R; linarith
    exact ⟨⟨h1,h2,h3,h4,fun i h' =>
      ⟨((h5 i h').1.trans er),((h5 i h').2.trans er)⟩⟩,h6⟩
  obtain ⟨inj,proper,card,dist⟩ := Charts.sites_data hg hp ho
  obtain ⟨t,ht,ht',ht'',h₁,h₂,h₃,E,mark,symmetry,large⟩ := dense_marked hU hi inj hR he
    (fun X hx => (hN X hx).1.2.2.1) (fun X hx => (hN X hx).1.2.2.2.1)
    (fun X hx i hi => ((hN X hx).1.2.2.2.2 i hi).1)
    (fun X hx i hi => ((hN X hx).1.2.2.2.2 i hi).2)
    size ee ma mb high.le
  have failure := few P hn₀ hp hd G hg hg' o e ho U hu I hi hN
    (mass_weaken ma ed) (mass_weaken mb ed) t ht ht' ht'' E mark symmetry
  rw [← card] at failure
  have hdist := dist.trans (hd.trans (Nat.mul_le_mul_left C pg))
  rw [← mul_assoc,mul_comm C 2,← card] at hdist
  have small := count _ _ (by rw [card]; omega) proper hdist G U (sites (array o e))
    (by rw [card]; exact le) (fun x _ => mem_image_of_mem _ (mem_univ x)) inj
    _ I hi _ _ (h₁.mono ex) (h₂.mono ex) _ h₃ E mark failure
  rw [card] at small
  exact count_conflict (by exact_mod_cast (show 0 < G.card from by omega)) hl
    (by exact_mod_cast ug) large small gap

theorem packing_of_failures (h : FewFailures) : Core.Packing :=
  packing_of_residual (residual_of_failures h)

#print axioms packing_of_failures

end Erdos657.Geometry
