import TensorTransfer

/-!
# Only motions repeated in both orders remain in the packing estimate
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Core Erdos657.Derivative
open scoped Classical


variable {K : Subfield ℝ}

def frequency (E : Finset (PairSite K)) (p : Quad K) :=
  ((couples E).filter fun q => spin q = spin p).card

def twice (E : Finset (PairSite K)) (H : ℕ) :=
  (couples E).filter fun p => H < frequency E p ∧ H < frequency E (rev p)

def DoubleRich : Prop :=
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
      ((twice E H).card : ℝ) ≤ β * G.card^3




theorem reject_count {ι J : Type} (U : Finset ι) (a : ι → Plane K) (I : Finset J)
    (u v : J → ι → ℂ) (c : ℝ) (E : Finset (PairSite K)) (H : ℕ)
    (symm : ∀ e ∈ E, e.swap ∈ E) :
    (rejects U a I u v c E H).card ≤ (twice E H).card + 2*(mismatches U a I u v c E).card := by
  let M := mismatches U a I u v c E
  let F := passes U a I u v c E H
  have test (p : Quad K) (h : p ∈ couples E) (fail : p ∉ F) (hm : p ∉ M) :
      H < frequency E p := by
    apply lt_of_not_ge
    intro hl
    apply fail
    refine mem_filter.mpr ⟨h,hl,?_⟩
    intro x hx y hy z hz w hw l r
    exact le_of_not_gt fun bad => hm
      (mem_filter.mpr ⟨h,x,hx,y,hy,z,hz,w,hw,l,r,bad⟩)
  have cover : rejects U a I u v c E H ⊆ twice E H ∪ (M ∪ M.image rev) := by
    intro p h
    obtain ⟨hp,h₁,h₂⟩ := mem_filter.mp h
    by_cases l : p ∈ M
    · exact mem_union_right _ (mem_union_left _ l)
    by_cases r : rev p ∈ M
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_,r,rev_rev p⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨hp,test p hp h₁ l,
      test _ (couples_rev symm hp) h₂ r⟩)
  rw [two_mul]
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl
    ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))))


theorem reject_of_tail (f : DoubleRich) : RejectBound := by
  intro C R η β hr he hb
  have hc : 0 < tol η := by unfold tol; positivity
  obtain ⟨H,δ,hδ,n₀,g⟩ := f C R η (β/2) hr he (by positivity)
  obtain ⟨ε,hε,cost⟩ := choose_cost (2*C+1 : ℕ) R
    (show 0 < tol η * (β/4) / 4 by positivity)
  refine ⟨H,min δ ε,lt_min hδ hε,n₀,?_⟩
  intro P hn hp hdist G hg hsize o e ho U hu I hi hn' hs ma mb t ht ht' ht'' u v D X E hm symm
  have w {b : ℝ} (h : min δ ε ≤ b) : min δ ε * I.card * (U.card : ℝ)^2 ≤
      b * I.card * (U.card : ℝ)^2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) (sq_nonneg _)
  have rich := g P hn hp hdist G hg hsize o e ho U hu I hi hn' (hs.mono (min_le_left _ _))
    (ma.trans (w (min_le_left _ _))) (mb.trans (w (min_le_left _ _))) t ht ht' ht'' E hm symm
  have bad := mismatch_bound hp hdist hg hsize ho hu hi hr hε hn' (hs.mono (min_le_right _ _))
    (ma.trans (w (min_le_right _ _))) (mb.trans (w (min_le_right _ _))) ht hc (by positivity : 0 < β/4)
    cost (hm.sub (fun x _ => mem_image_of_mem X (mem_univ x)))
  have h := Nat.cast_le (α := ℝ) |>.mpr (reject_count U X I u v (tol η) E H symm)
  push_cast at h
  exact h.trans ((add_le_add rich (mul_le_mul_of_nonneg_left bad
    (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by ring))

theorem packing_of_tail (h : DoubleRich) : Core.Packing :=
  packing_of_reject (reject_of_tail h)

#print axioms packing_of_tail

end Erdos657.Geometry
