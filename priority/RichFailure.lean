import RichScale
import TensorPairs

/-!
# Comparison failures on a marked edge set

A match may fail the norm test, the edge tensors may disagree, or its
motion may occur too often. The count of failures in both orders
controls the number of marked edges.
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {ι J : Type} {U : Finset ι} {I : Finset J} {u v : J → ι → ℂ}
  {K : Subfield ℝ} {P : Finset (Plane K)} {a : ι → Plane K}
  {D : ι → ℝ} {c R β : ℝ} {E : Finset (PairSite K)}

def Marked (U : Finset ι) (a : ι → Plane K) (I : Finset J) (u v : J → ι → ℂ)
    (D : ι → ℝ) (c : ℝ) (E : Finset (PairSite K)) : Prop :=
  ∀ e ∈ E, ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ a x = e.1 ∧ a y = e.2 ∧ Strong I u v D c x y

def succeeds (U : Finset ι) (a : ι → Plane K) (I : Finset J) (u v : J → ι → ℂ)
    (D : ι → ℝ) (c : ℝ) (E : Finset (PairSite K)) (H : ℕ) :=
  (couples E).filter fun p =>
    ((couples E).filter fun q => spin q = spin p).card ≤ H ∧
    ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ w ∈ U,
      (a x,a z) = leftPair p → (a y,a w) = rightPair p →
      RegularMatch I u v D x z ∧ RegularMatch I u v D y w ∧
      discrepancy I u v x y z w ≤ c * I.card

def failures (U : Finset ι) (a : ι → Plane K) (I : Finset J) (u v : J → ι → ℂ)
    (D : ι → ℝ) (c : ℝ) (E : Finset (PairSite K)) (H : ℕ) :=
  let F := succeeds U a I u v D c E H
  (couples E).filter fun p => p ∉ F ∧ rev p ∉ F

theorem success_cap (U : Finset ι) (a : ι → Plane K) (I : Finset J) (u v : J → ι → ℂ)
    (D : ι → ℝ) (c : ℝ) (E : Finset (PairSite K)) (H : ℕ) :
    Multiplicity (succeeds U a I u v D c E H) H := by
  let F := succeeds U a I u v D c E H
  intro g
  rcases (F.filter fun p => spin p = g).eq_empty_or_nonempty with h|⟨p,hp⟩
  · change (F.filter fun p => spin p = g).card ≤ H
    rw [h,card_empty]
    exact Nat.zero_le _
  obtain ⟨h₁,rfl⟩ := mem_filter.mp hp
  exact (card_le_card (filter_subset_filter _ (show F ⊆ couples E from filter_subset _ _))).trans
    (mem_filter.mp h₁).2.1

theorem Marked.sub (h : Marked U a I u v D c E) (ha : ∀ x ∈ U, a x ∈ P) :
    E ⊆ P ×ˢ P := by
  intro e he
  obtain ⟨x,hx,y,hy,_,h₁,h₂,_⟩ := h e he
  exact mem_product.mpr ⟨h₁ ▸ ha _ hx,h₂ ▸ ha _ hy⟩

theorem Marked.ne (h : Marked U a I u v D c E) (ha : Function.Injective a) :
    ∀ e ∈ E, e.1 ≠ e.2 := by
  intro e he
  obtain ⟨x,_,y,_,ne,h₁,h₂,_⟩ := h e he
  exact fun e' => ne (ha (h₁.trans (e'.trans h₂.symm)))


theorem marked_count (C H : ℕ) (hr : 0 < R) (hc : 0 < c) (hb : 0 < β) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
      n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
      ∀ (ι : Type) (U : Finset ι) (a : ι → Plane K), U.card ≤ P.card →
      (∀ x ∈ U, a x ∈ P) → Function.Injective a → ∀ (J : Type) (I : Finset J), I.Nonempty →
      ∀ u v : J → ι → ℂ, Controlled U I R ε u → Controlled U I R ε v →
      ∀ D : ι → ℝ, (∀ x ∈ U, 0 ≤ D x) →
      ∀ E, Marked U a I u v D c E →
      ((failures U a I u v D c E H).card : ℝ) ≤ β * P.card^3 →
      (E.card : ℝ)^2 ≤ 3 * C * β * P.card^4 := by
  obtain ⟨δ,hδ,n₀,g⟩ := sparse_agreement C H hr hc hb
  refine ⟨δ,hδ,n₀,?_⟩
  intro K P hn hp hd ι U a size ha inj J I hi u v hu hv D hD E mark bad
  let F := succeeds U a I u v D c E H
  have sub : F ⊆ couples E := filter_subset _ _
  have hne : ∀ p ∈ F, p.1.1 ≠ p.1.2 :=
    fun _ h => mark.ne inj _ (mem_product.mp (mem_filter.mp (sub h)).1).1
  have good : (F.card : ℝ) ≤ β * P.card^3 := by
    refine g K P hn hp hd ι U a size ha J I hi u v hu hv D hD F
      (sub.trans (couples_sub (mark.sub ha))) hne (success_cap U a I u v D c E H) ?_
    intro p h
    obtain ⟨hl,hr'⟩ := mem_product.mp (mem_filter.mp (sub h)).1
    obtain ⟨x,hx,y,hy,_,ex,ey,s⟩ := mark _ hl
    obtain ⟨w,hw,z,hz,_,ew,ez,s'⟩ := mark _ hr'
    have eq : Strong I u v D c z w := by
      have t : tensorSq I u v z w = tensorSq I u v w z := by
        unfold tensorSq
        refine sum_congr rfl fun i _ => ?_
        rw [show tensor (u i) (v i) z w = tensor (u i) (v i) w z by unfold tensor; ring]
      unfold Strong
      rw [t,mul_comm (D z)]
      exact s'
    have l : (a x,a z) = leftPair p := Prod.ext ex ez
    have r : (a y,a w) = rightPair p := Prod.ext ey ew
    exact ⟨x,hx,y,hy,z,hz,w,hw,l,r,s,eq,(mem_filter.mp h).2.2 x hx y hy z hz w hw l r⟩
  have hl : (E.card : ℝ)^2 ≤ (C*P.card : ℕ) * ((couples E).card : ℝ) := by
    exact_mod_cast (couples_lower (mark.sub ha) (mark.ne inj)).trans (Nat.mul_le_mul_right _ hd)
  have split : ((couples E).card : ℝ) ≤ 2*F.card + ((failures U a I u v D c E H).card : ℝ) := by
    exact_mod_cast couples_split E F
  have total : ((couples E).card : ℝ) ≤ 3*β*P.card^3 := by linarith only [split,bad,good]
  push_cast at hl
  exact hl.trans ((mul_le_mul_of_nonneg_left total (by positivity)).trans_eq (by ring))

#print axioms marked_count

end Erdos657.Geometry
