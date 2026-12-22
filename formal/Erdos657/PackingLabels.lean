import Erdos657.Derivative

/-!
# Bounded outputs on the common distance labels

The label set is the ambient squared distances together with zero. For
each normalized image take the output on any representative in the chart,
and extend by zero on unused labels. The bound holds on the entire list.
-/

namespace Erdos657.Packing
open Finset
open scoped Classical

theorem labels {C : ℕ} {P G : Finset Core.Point}
    (hp : Reduction.Proper P) (hD : (Shapes.distances P).card ≤ C * P.card)
    (hGP : G ⊆ P) (hg : 7 * P.card ≤ 8 * G.card) {o e : G} (he : e ≠ o)
    {U : Finset G} (hu : 8 * Uᶜ.card < G.card) :
    U.Nonempty ∧ ∃ (D : Finset ℝ) (d : G → G → ℝ),
      D.card ≤ (2 * C + 1) * U.card ∧
      (∀ x ∈ U, ∀ y ∈ U, d x y ∈ D) ∧
      (∀ x ∈ U, Set.InjOn (d x) U) ∧
      ∀ {R : ℝ} (f : Core.Image (Core.array o e)) (s t : Derivative.Vec),
        Core.Normalized U R (Core.row (Core.array o e) f s t) →
        ∃ w : ℝ → ℂ, (∀ r ∈ D, ‖w r‖ ≤ 4 * R ^ 2) ∧
          ∀ x ∈ U, ∀ y ∈ U, Rigidity.distSq (Core.row (Core.array o e) f s t x)
            (Core.row (Core.array o e) f s t y) = w (d x y) := by
  rw [card_compl, Fintype.card_coe] at hu
  have hn : 0 < U.card := by omega
  have hsize : P.card ≤ 2 * U.card := by omega
  let D := insert 0 (Shapes.distances P)
  let d (x y : G) := Core.d x y
  refine ⟨card_pos.mp hn, D, d, ?_, ?_, ?_, ?_⟩
  · have h₁ : D.card ≤ (Shapes.distances P).card + 1 := card_insert_le _ _
    have h₂ := Nat.mul_le_mul_left C hsize
    rw [show (2 * C + 1) * U.card = C * (2 * U.card) + U.card by ring]
    omega
  · intro x _ y _
    by_cases h : d x y = 0
    · exact mem_insert.mpr (.inl h)
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨h, mem_image.mpr
      ⟨(x.val, y.val), mem_product.mpr ⟨hGP x.2, hGP y.2⟩, rfl⟩⟩))
  · intro x _ y _ z _ h
    exact Subtype.ext (Core.pin_inj hp (hGP x.2) (hGP y.2) (hGP z.2) h)
  intro R f s t hx
  let X := Core.row (Core.array o e) f s t
  let E (r : ℝ) (p : G × G) := p.1 ∈ U ∧ p.2 ∈ U ∧ d p.1 p.2 = r
  let w (r : ℝ) : ℂ :=
    if h : ∃ p, E r p then Rigidity.distSq (X h.choose.1) (X h.choose.2) else 0
  refine ⟨w, ?_, ?_⟩
  · intro r _
    unfold w
    split
    · rename_i h
      obtain ⟨ha, hb⟩ := hx.2.2.2.2 _ h.choose_spec.1
      obtain ⟨hc, hd⟩ := hx.2.2.2.2 _ h.choose_spec.2.1
      rw [Rigidity.distSq, norm_mul]
      have h₁ := (norm_sub_le _ _).trans (add_le_add ha hc)
      have h₂ := (norm_sub_le _ _).trans (add_le_add hb hd)
      exact (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans_eq
        (by ring)
    · rw [norm_zero]
      positivity
  intro x hx' y hy
  have h : ∃ p, E (d x y) p := ⟨(x,y), hx', hy, rfl⟩
  have heq := (Core.split_eq he x y h.choose.1 h.choose.2).mpr h.choose_spec.2.2.symm
  unfold w
  rw [dif_pos h]
  simp only [X, Core.row, Function.comp_apply, Rigidity.distSq_normalize, heq]

end Erdos657.Packing
