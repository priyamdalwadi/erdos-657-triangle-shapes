import SelectedFailures
import TensorFluct
import PairReject

/-!
# Five statistics eliminate irregular matches

Only multiplicity and tensor discrepancy remain in the test.
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Core Erdos657.Derivative
open scoped Classical

/-- For small residual Gram masses, only a small proportion on the n³ scale
can fail in both orders among the marked equal-length comparisons.
The threshold H and the precision ε must work uniformly in the population. -/
def RejectBound : Prop :=
  ∀ C : ℕ, ∀ R η β : ℝ, 1 ≤ R → 0 < η → 0 < β →
  ∃ H : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ P : Finset Point, n₀ ≤ P.card →
    Proper P → (distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card → ∀ o e : G, e ≠ o →
    ∀ U : Finset G, 8 * Uᶜ.card < G.card →
    ∀ I : Finset (G → Vec), I.Nonempty →
    (∀ X ∈ I, Admits (array o e) U R X) →
    Selected U I ε →
    mass U I (noise I first) ≤ ε * I.card * (U.card : ℝ)^2 →
    mass U I (noise I second) ≤ ε * I.card * (U.card : ℝ)^2 →
    ∀ t : ℝ, 0 < t → t ≤ cutoff R η → t⁻¹ ≤ cutoff R η →
    let u := stretch t (noise I first)
    let v := stretch t⁻¹ (noise I second)
    let D := adjusted I u v (allowance (height R η) η)
    let X := sites (array o e)
    ∀ E, Marked U X I u v D (tol η) E → (∀ e ∈ E, e.swap ∈ E) →
      ((rejects U X I u v (tol η) E H).card : ℝ) ≤ β * G.card^3



theorem Selected.match_count {ι : Type} {U : Finset ι} {I : Finset (ι → Vec)}
    {R L t d ε β : ℝ} (h : Selected U I ε) (hi : I.Nonempty)
    (hr : 1 ≤ R) (hn : ∀ X ∈ I, Normalized U R X)
    (ht : 0 < t) (ht' : t ≤ L) (ht'' : t⁻¹ ≤ L)
    (hd : 0 < d)
    (he : 128 * L ^ 2 * R ^ 2 * (1 + 2 * R) * ε ≤ d^2 * β) :
    ((irregular U I (stretch t (noise I first)) (stretch t⁻¹ (noise I second)) d).card : ℝ)
      ≤ β * U.card^2 := by
  have m := card_pos.mpr hi
  have hmass := mass_stretched_intensity ht ht' ht'' hr
    (fun X hx x h' => ((hn X hx).2.2.2.2 x h').1)
    (fun X hx x h' => ((hn X hx).2.2.2.2 x h').2) h.fst h.snd h.sqFst h.sqSnd
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < d^2 * I.card)
  refine ((irregular_count U I _ _ hd).trans hmass).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (Nat.cast_nonneg I.card)) (sq_nonneg (U.card : ℝ))).trans_eq (by ring)

theorem selected_of_reject (f : RejectBound) : SelectedFailures := by
  intro C R η β hr he hb
  let L := cutoff R η
  let d := allowance (height R η) η
  have rp : 0 < R := by linarith
  have hd : 0 < d := allowance_pos _ he
  have hl : 0 < L := by unfold L cutoff; positivity
  let A := 128 * L ^ 2 * R ^ 2 * (1 + 2 * R)
  have ap : 0 < A := by unfold A; positivity
  obtain ⟨H,δ,hδ,n₀,g⟩ := f C R η (β/2) hr he (by positivity)
  let ε := min δ (d^2 * (β / 8) / A)
  have hε : 0 < ε := by unfold ε; positivity
  have h₁ : ε ≤ δ := min_le_left _ _
  have h₂ : A * ε ≤ d^2 * (β/8) := (le_div_iff₀' ap).mp (min_le_right _ _)
  refine ⟨H,ε,hε,n₀,?_⟩
  intro P hn hp hdist G hg hsize o e ho U hu I hi hn' hs ma mb t ht ht' ht'' u v D X E hm symm
  let Q := univ.image X
  have m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg I.card))
    (sq_nonneg (U.card : ℝ))
  have rej := g P hn hp hdist G hg hsize o e ho U hu I hi hn' (hs.mono h₁)
    (ma.trans m) (mb.trans m) t ht ht' ht'' E hm symm
  have bound := hs.match_count hi hr (fun X hx => (hn' X hx).1) ht ht' ht'' hd h₂
  have le : U.card ≤ G.card := by simpa only [Fintype.card_coe] using card_le_univ U
  have bound' : ((irregular U I u v d).card : ℝ) ≤ β / 8 * G.card^2 :=
    bound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr le) _)
      (by positivity))
  obtain ⟨_,proper,card,_⟩ := Charts.sites_data hg hp ho
  have hQ : ∀ x ∈ U, X x ∈ Q := fun _ _ => mem_image_of_mem _ (mem_univ _)
  have cut := failures_le proper (hm.sub hQ) U X I u v d (tol η) H
  rw [card] at cut
  have cut' := Nat.cast_le (α := ℝ) |>.mpr cut
  push_cast at cut'
  refine cut'.trans ((add_le_add rej (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left bound' (by norm_num : (0:ℝ) ≤ 4)) (Nat.cast_nonneg _))).trans_eq ?_)
  ring

theorem packing_of_reject (f : RejectBound) : Core.Packing :=
  packing_selected_failures (selected_of_reject f)

#print axioms packing_of_reject
end Erdos657.Geometry
