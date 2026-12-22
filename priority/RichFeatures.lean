import RichSample
import FiniteTilt
import TestScale

/-!
# Sparse correlations on comparisons of bounded multiplicity

The feature space can have arbitrary finite dimension. Each ordered
pair can carry two different features according to its role. Select matches
with a common finite sample and apply the localized incidence bound.
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open Erdos657.Packing
open scoped Classical

abbrev PairSite (K : Subfield ℝ) := Plane K × Plane K

def SparseCorrelations : Prop :=
  ∀ C H : ℕ, ∀ B η : ℝ, 0 < B → 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ,
    ∀ K : Subfield ℝ, ∀ P : Finset (Plane K), n₀ ≤ P.card → Proper P →
    (distances P).card ≤ C * P.card →
    ∀ (V : Type) (M : Finset V) (π : V → PairSite K),
    (∀ v ∈ M, π v ∈ P ×ˢ P) → M.card ≤ 2*P.card^2 → ∀ (Ω : Type) (A : Finset Ω), A.Nonempty →
    ∀ (Z : V → Ω → ℝ) (ρ : V → V → ℝ),
    (∀ x ∈ M, ∀ y ∈ M, Tilt.Pair A (Z x) (Z y) (ρ x y)) →
    (∀ x ∈ M, ∀ i ∈ A, |Z x i| ≤ B) →
    ((Tilt.closePairs M ρ).card : ℝ) ≤ δ * P.card^4 →
    ∀ S ⊆ cycles P P, (∀ p ∈ S, p.1.1 ≠ p.1.2) → Multiplicity S H →
    (∀ p ∈ S, ∃ x ∈ M, ∃ y ∈ M, π x = leftPair p ∧ π y = rightPair p ∧ 0.45 ≤ ρ x y) →
    (S.card : ℝ) ≤ η * P.card^3

theorem sparse_correlations : SparseCorrelations := by
  intro C H B η hb he
  obtain ⟨d,hd,hL,hb',t,W,hW,ht,hgap⟩ := test_scale H hb he
  obtain ⟨n₀,count⟩ := local_bound C W hW
  let L := (t : ℝ)*d^2
  refine ⟨smallRate L,Real.exp_pos _,n₀,?_⟩
  intro K P hn hp hdist V M π incl hm' Ω A ha Z ρ hpair bound hclose S hs hm mult hoge
  let F := fun w : Fin t → Ω => (Tilt.selected M Z d w).image π
  have sub' : ∀ w ∈ Tilt.draws A t, F w ⊆ P ×ˢ P :=
    fun _ _ _ h => by
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact incl _ (mem_filter.mp hv).1
  have low (p) (h : p ∈ S) : (Tilt.draws A t).card * largeRate L ≤
      (((Tilt.draws A t).filter fun w => leftPair p ∈ F w ∧ rightPair p ∈ F w).card : ℝ) := by
    obtain ⟨x,hx,y,hy,ex,ey,hxy⟩ := hoge p h
    have hv := Tilt.selected_pair ha hpair bound hd.le hL hb' ht hx hy hxy
    refine hv.trans (Nat.cast_le.mpr (card_le_card ?_))
    intro w hw
    obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨h₁,mem_image.mpr ⟨x,h₂,ex⟩,mem_image.mpr ⟨y,h₃,ey⟩⟩
  have high : (∑ w ∈ Tilt.draws A t, ((F w).card : ℝ)^2) ≤
      (Tilt.draws A t).card * (threshold L * P.card)^4 := by
    rw [Tilt.card_draws,Nat.cast_pow]
    have le (w : Fin t → Ω) : ((F w).card : ℝ)^2 ≤ ((Tilt.selected M Z d w).card : ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr card_image_le) _
    refine ((sum_le_sum fun w _ => le w).trans
      (Tilt.second_moment ha hpair bound hd.le hL hb' ht)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hsize : (M.card : ℝ) ≤ 2*(P.card : ℝ)^2 := by exact_mod_cast hm'
    have hsize' : (M.card : ℝ)^2 ≤ 4*(P.card : ℝ)^4 :=
      (pow_le_pow_left₀ (by positivity) hsize 2).trans_eq (by ring)
    change (M.card : ℝ)^2 * smallRate L + _ ≤ _
    rw [mul_pow]
    have hh := mul_le_mul_of_nonneg_right (rate_overlap (L := L) ht)
      (by positivity : (0 : ℝ) ≤ (P.card : ℝ)^4)
    linarith only [hclose,mul_le_mul_of_nonneg_right hsize' (show 0 ≤ smallRate L from (Real.exp_pos _).le),hh]
  have test := sampled_bound count hn hp hdist hs hm mult
    (Tilt.draws_nonempty ha t) F sub' (show 0 ≤ threshold L from (Real.exp_pos _).le) low high
  have ha' : 0 < largeRate L := by unfold largeRate; positivity
  apply le_of_mul_le_mul_left _ (show 0 < (W : ℝ) * largeRate L by positivity)
  calc
    _ = (W : ℝ) * S.card * largeRate L := by ring
    _ ≤ _ := test
    _ ≤ _ := (mul_le_mul_of_nonneg_right hgap.le
      (by positivity : (0 : ℝ) ≤ (P.card : ℝ)^3)).trans (le_of_eq (by unfold L; ring))

#print axioms sparse_correlations
end Erdos657.Geometry
