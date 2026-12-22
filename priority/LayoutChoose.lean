import LayoutChooseRadius

/-!
# From separated disk partitions to the simultaneous metric layout

Expanding each cut radius by a monotone function leaves the finite
cells unchanged and avoids the forbidden annuli of every pair at once.
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset Erdos657.Geometry.Grid
open scoped Classical

variable {ι : Type} {P V : Finset ι} {Z : ι → ℂ} {E : ι → ℝ}
  {t : ℕ → ι → ℝ} {L B : ℕ} {ε η H : ℝ}


theorem expanded_near (count : (P.image Z).card ≤ B) (huge : layoutGap B ≤ H)
    {s d : ℝ} (hs : 0 < s) (gap : d ≤ s ∨ H*s ≤ d) :
    d ≤ expanded P Z B s ↔ d ≤ s := by
  obtain ⟨lo,up,_⟩ := expanded_spec count hs
  constructor
  · intro e
    exact gap.resolve_right (e.trans_lt (up.trans_le
      (mul_le_mul_of_nonneg_right huge hs.le))).not_ge
  intro e
  linarith only [hs,e,lo]

theorem expanded_disk (count : (P.image Z).card ≤ B) (huge : layoutGap B ≤ H)
    {x : ι} {s : ℝ} (hs : 0 < s)
    (gap : ∀ y ∈ P, ‖Z y-Z x‖ ≤ s ∨ H*s ≤ ‖Z y-Z x‖) :
    disk P Z (expanded P Z B s) x = disk P Z s x := by
  ext y
  simp only [disk,mem_filter]
  exact and_congr_right fun hy => expanded_near count huge hs (gap y hy)

theorem expanded_metric (count : (P.image Z).card ≤ B)
    (huge : layoutGap B ≤ H) (pos : ∀ i ≤ L, ∀ x ∈ P, 0 < t i x)
    (anti : ∀ i < L, ∀ x ∈ P, t (i+1) x ≤ t i x)
    (same : ∀ i ≤ L, ∀ x ∈ P, ∀ y ∈ P, ‖Z y-Z x‖ ≤ t i x → t i y = t i x)
    (gap : ∀ i ≤ L, ∀ x ∈ P, ∀ y ∈ P, ‖Z y-Z x‖ ≤ t i x ∨ H*t i x ≤ ‖Z y-Z x‖) :
    MetricCuts P Z (fun i x => expanded P Z B (t i x)) L 2 (distortion B) := by
  let R (i : ℕ) (x : ι) := expanded P Z B (t i x)
  have step (i : ℕ) (hi : i < L) (x : ι) (hx : x ∈ P) :
      R (i+1) x ≤ R i x := expanded_mono count (pos _ hi _ hx) (anti _ hi _ hx)
  constructor
  · intro i hi x hx
    exact (mul_pos (by norm_num) (pos i hi x hx)).trans_le (expanded_spec count
      (pos i hi x hx)).1
  · intro i hi j ji x hx
    change R i x ≤ R j x
    induction i,ji using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih => exact (step i hi x hx).trans (ih (Nat.le_of_succ_le hi))
  · intro i hi x hx y hy h
    rw [same i hi x hx y hy ((expanded_near count huge
      (pos _ hi _ hx) (gap i hi x hx y hy)).mp h)]
  · intro i hi z hz
    exact (expanded_spec count (pos i hi z hz)).2.2
  intro i hi x hx
  rw [div_self (by norm_num : (2:ℝ) ≠ 0),one_mul]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y hy
  obtain ⟨hy,e⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,e.trans (step i hi x hx)⟩

theorem layout_expand (sub : V ⊆ P) (count : (P.image Z).card ≤ B)
    (huge : layoutGap B ≤ H) (pos : ∀ i ≤ L, ∀ x ∈ P, 0 < t i x)
    (anti : ∀ i < L, ∀ x ∈ P, t (i+1) x ≤ t i x)
    (same : ∀ i ≤ L, ∀ x ∈ P, ∀ y ∈ P, ‖Z y-Z x‖ ≤ t i x → t i y = t i x)
    (gap : ∀ i ≤ L, ∀ x ∈ P, ∀ y ∈ P, ‖Z y-Z x‖ ≤ t i x ∨ H*t i x ≤ ‖Z y-Z x‖)
    (split : ∀ i < L, ∀ x ∈ V, ((disk P Z (t (i+1) x) x).card:ℝ) ≤
      ε/2 * (disk P Z (t i x) x).card)
    (terminal : ∀ x ∈ P, 16*E x ≤ t L x)
    (resolution : ∀ x ∈ P, ∀ y ∈ P, Z y ≠ Z x → 16*distortion B*E x ≤ ‖Z y-Z x‖)
    (occupancy : ∀ z ∈ P, (P.image (terminalDisk P Z t L)).card *
      ((cell P Z (Z z)).card:ℝ) ≤ η * P.card) :
    Layout P V Z E (fun i x => expanded P Z B (t i x)) L B ε η := by
  have eq (i : ℕ) (hi : i ≤ L) (x : ι) (hx : x ∈ P) :
      disk P Z (expanded P Z B (t i x)) x = disk P Z (t i x) x :=
    expanded_disk count huge (pos _ hi _ hx) (gap _ hi _ hx)
  refine ⟨count,expanded_metric count huge pos anti same gap,?_,?_,resolution,?_⟩
  · intro i hi x hx
    rw [eq _ hi x (sub hx),eq _ hi.le x (sub hx)]
    exact split i hi x hx
  · intro x hx
    have p := pos L le_rfl x hx
    linarith only [terminal x hx,p,(expanded_spec count p).1]
  intro z hz
  have e : P.image (terminalDisk P Z (fun i x => expanded P Z B (t i x)) L) =
      P.image (terminalDisk P Z t L) := image_congr (eq L le_rfl)
  rw [e]
  exact occupancy z hz

theorem layout_choose (sub : V ⊆ P) (count : (P.image Z).card ≤ B)
    (huge : layoutGap B ≤ H) (pos : ∀ i ≤ L, ∀ x ∈ P, 0 < t i x)
    (anti : ∀ i < L, ∀ x ∈ P, t (i+1) x ≤ t i x)
    (same : ∀ i ≤ L, ∀ x ∈ P, ∀ y ∈ P, ‖Z y-Z x‖ ≤ t i x → t i y = t i x)
    (gap : ∀ i ≤ L, ∀ x ∈ P, ∀ y ∈ P, ‖Z y-Z x‖ ≤ t i x ∨ H*t i x ≤ ‖Z y-Z x‖)
    (split : ∀ i < L, ∀ x ∈ V, ((disk P Z (t (i+1) x) x).card:ℝ) ≤
      ε/2 * (disk P Z (t i x) x).card)
    (terminal : ∀ x ∈ P, 16*E x ≤ t L x)
    (resolution : ∀ x ∈ P, ∀ y ∈ P, Z y ≠ Z x → 16*distortion B*E x ≤ ‖Z y-Z x‖)
    (occupancy : ∀ z ∈ P, (P.image (terminalDisk P Z t L)).card *
      ((cell P Z (Z z)).card:ℝ) ≤ η * P.card) :
    ∃ R, Layout P V Z E R L B ε η :=
  ⟨_,layout_expand sub count huge pos anti same gap split terminal resolution occupancy⟩

#print axioms layout_choose
end Erdos657.Geometry.Tree
