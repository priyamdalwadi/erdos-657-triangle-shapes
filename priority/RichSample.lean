import RichLocal

/-!
# Finite sampling inequality for comparisons

An arbitrary selection of match sets, indexed by a finite probability
space with the uniform law, is allowed. Two Cauchy inequalities give
the three-quarters power of the second moment.
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {Ω α β : Type*} {K : Subfield ℝ}

theorem fourth_moment (T : Finset Ω) (L : Ω → Finset α) {u : ℝ}
    (hu : 0 ≤ u)
    (h : (∑ t ∈ T, ((L t).card : ℝ)^2) ≤ T.card * u^4) :
    (∑ t ∈ T, ((L t).card : ℝ) * (Nat.sqrt (L t).card : ℝ)) ≤ T.card * u^3 := by
  let f := fun t => ((L t).card : ℝ)
  let g := fun t => (Nat.sqrt (L t).card : ℝ)
  have e : (∑ t ∈ T, f t) ≤ T.card * u^2 := by
    have cs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) f
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
    apply le_of_sq_le_sq _ (by positivity)
    refine cs.trans ((mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ T.card)).trans ?_)
    exact le_of_eq (by ring)
  have hg : (∑ t ∈ T, g t ^ 2) ≤ T.card * u^2 := by
    refine le_trans (sum_le_sum fun t (_ : t ∈ T) => show g t ^ 2 ≤ f t from ?_) e
    unfold g f
    exact_mod_cast Nat.sqrt_le' (L t).card
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq T f g).trans ?_
  exact (mul_le_mul h hg (by positivity) (by positivity)).trans (le_of_eq (by ring))

def selected [DecidableEq β] (S : Finset α) (x y : α → β) (L : Finset β) : Finset α :=
  S.filter fun p => x p ∈ L ∧ y p ∈ L

theorem double_sample [DecidableEq β] (T : Finset Ω) (S : Finset α) (x y : α → β) (L : Ω → Finset β) :
    ∑ t ∈ T, (selected S x y (L t)).card =
      ∑ p ∈ S, (T.filter fun t => x p ∈ L t ∧ y p ∈ L t).card := by
  simp only [selected,card_filter]
  rw [sum_comm]

def leftPair (p : Quad K) := (p.1.1,p.2.2)
def rightPair (p : Quad K) := (p.1.2,p.2.1)

variable {C W n₀ H : ℕ}

def LocalBound (C W n₀ : ℕ) : Prop :=
  ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    ∀ L ⊆ P ×ˢ P, ∀ S ⊆ cycles P P, Matches S L → ∀ H : ℕ, Multiplicity S H →
    W * S.card ≤ H * (8134945 * P.card^3 + 4067472 * W * L.card * Nat.sqrt L.card)

theorem local_bound (C W : ℕ) (hw : 0 < W) : ∃ n₀, LocalBound C W n₀ := localized C W hw

theorem sampled_bound (count : LocalBound C W n₀) {P : Finset (Plane K)} {S : Finset (Quad K)}
    (hn : n₀ ≤ P.card) (hp : Proper P) (hd : (distances P).card ≤ C * P.card)
    (hs : S ⊆ cycles P P) (ne : ∀ p ∈ S, p.1.1 ≠ p.1.2) (mult : Multiplicity S H)
    {T : Finset Ω} (ht : T.Nonempty) (L : Ω → Finset (Plane K × Plane K))
    (sub : ∀ t ∈ T, L t ⊆ P ×ˢ P) {a u : ℝ} (hu : 0 ≤ u)
    (lower : ∀ p ∈ S, T.card * a ≤
      ((T.filter fun t => leftPair p ∈ L t ∧ rightPair p ∈ L t).card : ℝ))
    (upper : (∑ t ∈ T, ((L t).card : ℝ)^2) ≤ T.card * (u * P.card)^4) :
    W * (S.card : ℝ) * a ≤ H * (8134945 + 4067472 * W * u^3) * P.card^3 := by
  let J := fun t => selected S leftPair rightPair (L t)
  have lo : (S.card : ℝ) * (T.card * a) ≤ ∑ t ∈ T, ((J t).card : ℝ) := by
    have ht' := sum_le_sum lower
    rw [sum_const,nsmul_eq_mul] at ht'
    have e := congrArg (fun n : ℕ => (n : ℝ)) (double_sample T S leftPair rightPair L)
    push_cast at e
    exact ht'.trans_eq e.symm
  let f := fun t => ((L t).card : ℝ) * (Nat.sqrt (L t).card : ℝ)
  have bound (t) (h : t ∈ T) : W * ((J t).card : ℝ) ≤
      H * (8134945 * (P.card : ℝ)^3 + 4067472 * W * f t) := by
    have hj : J t ⊆ S := filter_subset _ _
    have hm : Matches (J t) (L t) :=
      fun p h' => ⟨ne p (hj h'),(mem_filter.mp h').2⟩
    have hb := count K P hn hp hd (L t) (sub t h) (J t) (hj.trans hs) hm H (mult.mono hj)
    unfold f
    rw [← mul_assoc (4067472 * (W : ℝ))]
    exact_mod_cast hb
  have sum := sum_le_sum bound
  rw [← mul_sum,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at sum
  have fourth := fourth_moment T L (show 0 ≤ u * P.card by positivity) upper
  apply le_of_mul_le_mul_left _ (show 0 < (T.card : ℝ) by exact_mod_cast card_pos.mpr ht)
  calc
    _ = W * ((S.card : ℝ) * (T.card * a)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left lo (by positivity)).trans sum
    _ ≤ (H : ℝ) * (T.card * (8134945 * (P.card : ℝ)^3) +
        4067472 * W * (T.card * (u * P.card)^3)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left fourth (by positivity))) (by positivity)
    _ = _ := by ring

#print axioms sampled_bound
end Erdos657.Geometry
