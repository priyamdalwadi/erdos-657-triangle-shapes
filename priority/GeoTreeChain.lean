import ZoomTreeTail

/-!
# Decomposing a finite set by scalar tests

The exclusion radii may vary with the points. A triangle inequality
suffices for transitivity of the separation test. If long chains are
absent, coloring by the length of a longest preceding chain is valid.
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset
open scoped Classical

variable {ι : Type} {m : ℕ}

def Chain (d : ι → ι → ℝ) (f : ι → ℝ) (T : Finset ι) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → d x y < |f y-f x|

theorem chain_or_color (U : Finset ι) (d : ι → ι → ℝ) (hm : 0 < m)
    (nn : ∀ x ∈ U, ∀ y ∈ U, 0 ≤ d x y)
    (sym : ∀ x y, d x y = d y x)
    (tri : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, d x z ≤ d x y + d y z)
    (f : ι → ℝ) :
    (∃ T ⊆ U, m ≤ T.card ∧ Chain d f T) ∨
    ∃ c : ι → Fin m, ∀ x ∈ U, ∀ y ∈ U, c x = c y → |f y-f x| ≤ d x y := by
  by_cases l : ∃ T ⊆ U, m ≤ T.card ∧ Chain d f T
  · exact Or.inl l
  right
  let prior (x : ι) := U.powerset.filter fun T =>
    Chain d f T ∧ ∀ z ∈ T, d z x < f x-f z
  have ex (x : ι) : ∃ T ∈ prior x, ∀ A ∈ prior x, A.card ≤ T.card := by
    have h : ∅ ∈ prior x := mem_filter.mpr
      ⟨mem_powerset.mpr (empty_subset _),by simp [Chain]⟩
    exact exists_max_image _ card ⟨_,h⟩
  choose T hT top using ex
  have spec (x : ι) : T x ⊆ U ∧ Chain d f (T x) ∧ ∀ z ∈ T x, d z x < f x-f z :=
    ⟨mem_powerset.mp (mem_filter.mp (hT x)).1,(mem_filter.mp (hT x)).2⟩
  have lt (x : ι) : (T x).card < m :=
    lt_of_not_ge fun h => l ⟨_,(spec x).1,h,(spec x).2.1⟩
  let c (x : ι) : Fin m := ⟨(T x).card,lt x⟩
  have step (x : ι) (hx : x ∈ U) (y : ι) (hy : y ∈ U) (e : d x y < f y-f x) :
      (T x).card < (T y).card := by
    obtain ⟨sub,chain,lo⟩ := spec x
    have no : x ∉ T x := fun h => by linarith only [lo x h,nn x hx x hx]
    have ins : insert x (T x) ∈ prior y := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx sub),?_,?_⟩
      · intro u hu v hv ne
        rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with rfl|hv
        · exact False.elim (ne rfl)
        · rw [sym,abs_sub_comm]
          exact (lo v hv).trans_le (le_abs_self _)
        · exact (lo u hu).trans_le (le_abs_self _)
        exact chain u hu v hv ne
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact e
      linarith only [tri z (sub hz) x hx y hy,lo z hz,e]
    have le := top y _ ins
    rwa [card_insert_of_notMem no] at le
  refine ⟨c,?_⟩
  intro x hx y hy eq
  have e : (T x).card = (T y).card := congrArg Fin.val eq
  rw [abs_le]
  constructor
  · by_contra! t
    exact (step y hy x hx (by rw [sym]; linarith only [t])).ne e.symm
  exact le_of_not_gt fun h => (step x hx y hy h).ne e

theorem heavy_color {α : Type} [Fintype α] {U : Finset ι} (hu : U.Nonempty)
    (c : ι → α) (m : ι → ℝ) (nn : ∀ x ∈ U, 0 ≤ m x) :
    ∃ x ∈ U, ∑ z ∈ U, m z ≤ Fintype.card α * (∑ z ∈ U with c z = c x, m z) := by
  let cost (a : α) := ∑ x ∈ U with c x = a, m x
  obtain ⟨a,ha,top⟩ := exists_max_image _ cost (hu.image c)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  refine ⟨x,hx,?_⟩
  have maps : Set.MapsTo c (U : Set ι) (U.image c) := fun _ h => mem_image_of_mem _ h
  have h := sum_le_sum top
  unfold cost at h
  rw [sum_fiberwise_of_maps_to maps,sum_const,nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _))
    (sum_nonneg fun _ hy => nn _ (mem_filter.mp hy).1))

#print axioms chain_or_color
end Erdos657.Geometry.Tree
