import FlexTails
import FlexTransfer

/-!
# Bounding the exceptional comparisons for arrays on the given sites
-/

noncomputable section
namespace Erdos657.Geometry.Arrays
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {K : Subfield ℝ} {U : Finset (Plane K)} {I : Finset (Plane K → Vec)}
  {E : Finset (PairSite K)} {C N : ℕ} {R ε ρ : ℝ}

def Rejections : Prop :=
  ∀ C : ℕ, ∀ R η β : ℝ, 1 ≤ R → 0 < η → 0 < β →
  ∃ H : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ K : Subfield ℝ, ∀ U : Finset (Plane K),
    n₀ ≤ U.card → U.Nonempty → Proper U → (distances U).card ≤ C * U.card →
    ∀ I : Finset (Plane K → Vec), I.Nonempty →
    (∀ X ∈ I, Admissible U R X) →
    Selected U I ε →
    mass U I (noise I first) ≤ ε * I.card * (U.card : ℝ)^2 →
    mass U I (noise I second) ≤ ε * I.card * (U.card : ℝ)^2 →
    ∀ t : ℝ, 0 < t → t ≤ cutoff R η → t⁻¹ ≤ cutoff R η →
    let u := stretch t (noise I first)
    let v := stretch t⁻¹ (noise I second)
    let D := adjusted I u v (allowance (height R η) η)
    let X : Plane K → Plane K := id
    ∀ E, Marked U X I u v D (tol η) E → (∀ e ∈ E, e.swap ∈ E) →
      ((rejects U X I u v (tol η) E H).card : ℝ) ≤ β * U.card^3

theorem rejections (f : Tails) : Rejections := by
  intro C R η β hr he hb
  have hc : 0 < tol η := by unfold tol; positivity
  obtain ⟨H,δ,hδ,n₀,g⟩ := f C R η (β/2) hr he (by positivity)
  obtain ⟨ε,hε,cost⟩ := choose_cost (2*C+1 : ℕ) R
    (show 0 < tol η * (β/4) / 4 by positivity)
  refine ⟨H,min δ ε,lt_min hδ hε,n₀,?_⟩
  intro K U hn hu hp hdist I hi hn' hs ma mb t ht ht' ht'' u v D X E hm symm
  have w {b : ℝ} (h : min δ ε ≤ b) : min δ ε * I.card * (U.card : ℝ)^2 ≤
      b * I.card * (U.card : ℝ)^2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) (sq_nonneg _)
  have rich := g K U hn hu hp hdist I hi hn' (hs.mono (min_le_left _ _))
    (ma.trans (w (min_le_left _ _))) (mb.trans (w (min_le_left _ _))) t ht ht' ht'' E hm symm
  have bad := array_mismatch hu hp hdist hi hr hε hn' (hs.mono (min_le_right _ _))
    (ma.trans (w (min_le_right _ _))) (mb.trans (w (min_le_right _ _))) ht hc (by positivity : 0 < β/4)
    cost (hm.sub (P := U) (fun _ hx => hx))
  have h := Nat.cast_le (α := ℝ) |>.mpr (reject_count U X I u v (tol η) E H symm)
  push_cast at h
  exact h.trans ((add_le_add rich (mul_le_mul_of_nonneg_left bad
    (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by ring))


def FailureBound : Prop :=
  ∀ C : ℕ, ∀ R η β : ℝ, 1 ≤ R → 0 < η → 0 < β →
  ∃ H : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ K : Subfield ℝ, ∀ U : Finset (Plane K),
    n₀ ≤ U.card → U.Nonempty → Proper U → (distances U).card ≤ C * U.card →
    ∀ I : Finset (Plane K → Vec), I.Nonempty →
    (∀ X ∈ I, Admissible U R X) →
    Selected U I ε →
    mass U I (noise I first) ≤ ε * I.card * (U.card : ℝ)^2 →
    mass U I (noise I second) ≤ ε * I.card * (U.card : ℝ)^2 →
    ∀ t : ℝ, 0 < t → t ≤ cutoff R η → t⁻¹ ≤ cutoff R η →
    let u := stretch t (noise I first)
    let v := stretch t⁻¹ (noise I second)
    let D := adjusted I u v (allowance (height R η) η)
    let X : Plane K → Plane K := id
    ∀ E, Marked U X I u v D (tol η) E → (∀ e ∈ E, e.swap ∈ E) →
      ((failures U X I u v D (tol η) E H).card : ℝ) ≤ β * U.card^3

theorem failure_bound (f : Rejections) : FailureBound := by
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
  intro K U hn hu hp hdist I hi hn' hs ma mb t ht ht' ht'' u v D X E hm symm
  have m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg I.card))
    (sq_nonneg (U.card : ℝ))
  have rej := g K U hn hu hp hdist I hi hn' (hs.mono h₁)
    (ma.trans m) (mb.trans m) t ht ht' ht'' E hm symm
  have bound := hs.match_count hi hr (fun X hx => (hn' X hx).1) ht ht' ht'' hd h₂
  have cut := failures_le hp (hm.sub (P := U) (fun _ hx => hx)) U X I u v d (tol η) H
  have cut' := Nat.cast_le (α := ℝ) |>.mpr cut
  push_cast at cut'
  refine cut'.trans ((add_le_add rej (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 4)) (Nat.cast_nonneg _))).trans_eq ?_)
  ring


#print axioms failure_bound
end Erdos657.Geometry.Arrays
