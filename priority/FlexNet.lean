import FlexData

/-!
# Finite nets for comparison-preserving arrays

The five statistics are selected on the given finite population. A
separate compactness bound controls the number of separated values
inside one normalized array.
-/
noncomputable section
namespace Erdos657.Geometry.Arrays
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical

private theorem relax_box {ι : Type} {U : Finset ι} {X : ι → Vec} {R S : ℝ}
    (h : Core.Normalized U R X) (hrs : R ≤ S) : Core.Normalized U S X :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun i hi =>
    ⟨((h.2.2.2.2 i hi).1.trans hrs),((h.2.2.2.2 i hi).2.trans hrs)⟩⟩

theorem packing_from_residual (res : Residual) : ArrayPacking := by
  intro C r δ hδ
  let R := max r 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have one : 1 ≤ R := le_max_right _ _
  let τ := δ / 256
  have ht : 0 < τ := by unfold τ; positivity
  have hB : 0 < budget R τ := by unfold budget; positivity
  let L := ((2*C+1 : ℕ) : ℝ)
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨e₀,he₀,n₀,hres⟩ := res C R (τ / budget R τ) one (by positivity)
  let ε := min e₀ (τ ^ 2 / (16 * L ^ 2 * R ^ 6))
  have he : 0 < ε := by unfold ε; positivity
  have hε : 16 * L ^ 2 * R ^ 6 * ε ≤ τ ^ 2 :=
    (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  let α := min e₀ (ε / (8*R))
  have hα : 0 < α := by unfold α; positivity
  have eα : 8*R*α ≤ ε := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  obtain ⟨N,hN⟩ := select_five one hα
  refine ⟨N+1,n₀+1,?_⟩
  intro K U hn hp hd
  have hu' : U.Nonempty := card_pos.mp (by omega)
  have hd' : ∀ x ∈ U, ∀ y ∈ U, lengthLabel x y ∈ allLabels U :=
    fun _ hx _ hy => label_mem hx hy
  have hc' : ((allLabels U).card : ℝ) ≤ L * U.card := by
    unfold L
    exact_mod_cast labels_size hu' hd
  let A := Admissible U R
  have bad : ∀ S : Finset (Plane K → Vec), S.card = N+1 → (∀ X ∈ S, A X) →
      ¬ Spread U (δ/4) S := by
    intro S hs ha hs'
    obtain ⟨I,hI,hi,sel⟩ := hN U S hu' (by omega) (fun X hx => (ha X hx).1)
    have hnorm : ∀ X ∈ I, A X := fun X hx => ha X (hI hx)
    obtain ⟨m₁,m₂⟩ := sel.masses hR.le (fun X hx => (hnorm X hx).1)
    have weak : 8*R*α*I.card*(U.card : ℝ)^2 ≤ ε*I.card*(U.card : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right eα (Nat.cast_nonneg _))
        (sq_nonneg _)
    have h₁ := m₁.trans weak
    have h₂ := m₂.trans weak
    have e' : ε * I.card * (U.card : ℝ)^2 ≤ e₀ * I.card * (U.card : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Nat.cast_nonneg _)) (sq_nonneg _)
    have hm := hres K U (by omega) hp hd I hnorm (sel.mono (min_le_left _ _))
      (h₁.trans e') (h₂.trans e')
    apply no_spread hu' hi hd' (proper_label hp) hc' hR ht he hε (fun X hx => (hnorm X hx).1)
      (fun X hx => gap_labels (hnorm X hx)) h₁ h₂ hm
    rw [show 64 * τ = δ/4 by unfold τ; ring]
    exact fun X hx Y hy => hs' X (hI hx) Y (hI hy)
  obtain ⟨bin,hbin⟩ := bins_of_no_spread hδ (Nat.succ_pos N) bad
  refine ⟨bin,?_⟩
  intro X Y hx hy
  exact hbin X Y ⟨relax_box hx.1 (le_max_left _ _),hx.2⟩
    ⟨relax_box hy.1 (le_max_left _ _),hy.2⟩

theorem separated_values (R μ : ℝ) (hμ : 0 < μ) :
    ∃ B : ℕ, ∀ K : Subfield ℝ, ∀ U : Finset (Plane K), ∀ X : Plane K → Vec,
      Core.Normalized U R X →
      (∀ x ∈ U, ∀ y ∈ U, X x ≠ X y → μ ≤ ‖X x - X y‖) →
      (U.image X).card ≤ B := by
  obtain ⟨S,_,cov⟩ := (isCompact_closedBall (0 : Vec) R).elim_nhds_subcover
    (fun z => Metric.ball z (μ/2)) (fun z _ => Metric.ball_mem_nhds z (by positivity))
  refine ⟨S.card,?_⟩
  intro K U X hX sep
  have close : ∀ z ∈ U.image X, ∃ c ∈ S, dist z c < μ/2 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have mem : X x ∈ Metric.closedBall (0 : Vec) R := by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le_iff.mpr (hX.2.2.2.2 x hx)
    obtain ⟨c,hc,h⟩ := Set.mem_iUnion₂.mp (cov mem)
    exact ⟨c,hc,Metric.mem_ball.mp h⟩
  choose! c hc hd using close
  apply card_le_card_of_injOn c (fun z hz => hc z hz)
  intro a ha b hb eq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  by_contra ne
  have left := hd _ ha
  rw [eq] at left
  have lt := (dist_triangle_right (X x) (X y) (c (X y))).trans_lt
    (add_lt_add left (hd _ hb))
  rw [add_halves, dist_eq_norm] at lt
  exact lt.not_ge (sep x hx y hy ne)

end Erdos657.Geometry.Arrays
