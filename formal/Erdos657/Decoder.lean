import Erdos657.Lower

/-!
# Combining predictions made from site labels

Predictions can use the labels of the sites, not just their displacement.
Mixing over labels turns an average over sampled triples into a single
predictor on the output pairs of each oriented shape. This proves the
logarithmic cost of sending the labels, including when the label cannot
be reconstructed from the displacement pair.
-/

noncomputable section
namespace Erdos657.Lower
open Finset Real Erdos657.Shapes Erdos657.Reduction

abbrev Vec2 (K : Subfield ℝ) := Plane K × Plane K
abbrev Tri (K : Subfield ℝ) := Plane K × Plane K × Plane K

variable {K : Subfield ℝ} {P : Finset (Plane K)}

theorem sum_over_samples (P : Finset (Plane K)) (f : Vec2 K → ℝ) :
    (∑ v ∈ support P, prob P v * f v) =
      (∑ t ∈ triples P, f (output t)) / (triples P).card := by
  have h : ∀ t ∈ triples P, output t ∈ support P :=
    fun _ ht => mem_image_of_mem _ ht
  rw [← sum_fiberwise_of_maps_to h (fun t => f (output t)), sum_div]
  apply sum_congr rfl
  intro v hv
  have he : ∑ t ∈ triples P with output t = v, f (output t) =
      ∑ _t ∈ triples P with output _t = v, f v := by
    refine sum_congr rfl fun t ht => ?_
    rw [(mem_filter.mp ht).2]
  rw [he, sum_const, nsmul_eq_mul, prob, div_mul_eq_mul_div]

/-- Label-specific predictors satisfy a Kraft bound separately at each shape.
Their average negative log loss is measured at the actual sampled labels. -/
structure LabelCode (P : Finset (Plane K)) (L : Type) where
  tag : Tri K → L
  q : L → Vec2 K → ℝ
  nonneg : ∀ l, ∀ v ∈ support P, 0 ≤ q l v
  pos : ∀ t ∈ triples P, 0 < q (tag t) (output t)
  budget : ∀ l, ∀ s ∈ shapes P, (∑ v ∈ support P with label v = s, q l v) ≤ 1

variable {L : Type} [Fintype L]

def LabelCode.cost (D : LabelCode P L) : ℝ :=
  (∑ t ∈ triples P, -log (D.q (D.tag t) (output t))) / (triples P).card

theorem LabelCode.combine [Nonempty L] (D : LabelCode P L) (hP : 3 ≤ P.card) {loss : ℝ}
    (h : log (Fintype.card L) + D.cost ≤ loss) : Recover P loss := by
  let m : ℝ := Fintype.card L
  have hm : 0 < m := by unfold m; exact_mod_cast (Fintype.card_pos (α := L))
  let mix (v : Vec2 K) := (∑ l : L, D.q l v) / m
  have lower (t) (ht : t ∈ triples P) : D.q (D.tag t) (output t) / m ≤ mix (output t) := by
    apply div_le_div_of_nonneg_right _ hm.le
    exact single_le_sum (fun l _ => D.nonneg l _ (mem_image_of_mem _ ht)) (mem_univ _)
  have hpos (t) (ht : t ∈ triples P) : 0 < mix (output t) :=
    lt_of_lt_of_le (div_pos (D.pos _ ht) hm) (lower _ ht)
  refine ⟨mix, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
    exact hpos t ht
  · intro s hs
    unfold mix
    rw [← sum_div, div_le_iff₀ hm, one_mul, sum_comm]
    simpa [m] using sum_le_sum (s := (univ : Finset L)) (fun l _ => D.budget l s hs)
  · rw [sum_over_samples P (fun v => -log (mix v))]
    have hn : (0 : ℝ) < (triples P).card := by exact_mod_cast card_pos.mpr (triples_nonempty hP)
    refine le_trans ?_ h
    calc
      _ ≤ (∑ t ∈ triples P, (log m + -log (D.q (D.tag t) (output t)))) /
          (triples P).card := by
        apply div_le_div_of_nonneg_right _ hn.le
        refine sum_le_sum fun t ht => ?_
        have hq := D.pos t ht
        have aux := log_le_log (div_pos hq hm) (lower _ ht)
        rw [log_div hq.ne' hm.ne'] at aux
        linarith only [aux]
      _ = _ := by
        rw [sum_add_distrib, add_div, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hn.ne']
        rfl

/-- In particular the ordered labels of two sites can be used as side
information even if many triples realize each displacement pair. -/
def SitePrediction : Prop :=
  ∀ C b : ℕ, ∃ M n₀ : ℕ, 0 < M ∧
    ∀ K : Subfield ℝ, DegreeAtMost K b → ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    ∃ D : LabelCode P (Fin M × Fin M), D.cost ≤ log P.card / 200

theorem recovery_of_labels (hc : SitePrediction) : RecoveryInput := by
  intro C b
  obtain ⟨M, n, hM, hs⟩ := hc C b
  let _ : NeZero M := ⟨hM.ne'⟩
  let m := Fintype.card (Fin M × Fin M)
  refine ⟨n + 3 + m ^ 200, ?_⟩
  intro K hK P hn hp hq
  obtain ⟨D, hcost⟩ := hs K hK P (by omega) hp hq
  have hm : 0 < (m : ℝ) := by exact_mod_cast Fintype.card_pos
  have hlarge : (m : ℝ)^200 ≤ P.card := by exact_mod_cast (show m^200 ≤ P.card by omega)
  have hlog := log_le_log (pow_pos hm 200) hlarge
  rw [log_pow] at hlog
  norm_num at hlog
  apply D.combine (by omega)
  change log m + D.cost ≤ _
  linarith

end Erdos657.Lower
