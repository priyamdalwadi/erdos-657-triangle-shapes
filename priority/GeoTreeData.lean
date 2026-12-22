import GeoTreeVisible
import GeoTreePrune

/-!
# Metric hypotheses for the visible case

The target population V must lose mass between successive cuts.
The terminal centers can be finer than the last target cut.
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset Erdos657.Geometry.Grid
open scoped Classical

variable {ι : Type} {P V : Finset ι} {Z : ι → ℂ} {E : ι → ℝ}
  {R : ℕ → ι → ℝ} {L B : ℕ} {ε η : ℝ} {ω : ℂ}

def terminalDisk (P : Finset ι) (Z : ι → ℂ) (R : ℕ → ι → ℝ) (L : ℕ) (x : ι) :=
  disk P Z (R L x) x

structure Layout (P V : Finset ι) (Z : ι → ℂ) (E : ι → ℝ) (R : ℕ → ι → ℝ)
    (L B : ℕ) (ε η : ℝ) : Prop where
  count : (P.image Z).card ≤ B
  cuts : MetricCuts P Z R L 2 (distortion B)
  split : ∀ i < L, ∀ x ∈ V, ((disk P Z (R (i+1) x) x).card:ℝ) ≤
    ε/2 * (disk P Z (R i x) x).card
  terminal : ∀ x ∈ P, 16*E x ≤ R L x
  resolution : ∀ x ∈ P, ∀ y ∈ P, Z y ≠ Z x → 16*distortion B*E x ≤ ‖Z y-Z x‖
  occupancy : ∀ z ∈ P, (P.image (terminalDisk P Z R L)).card *
    ((cell P Z (Z z)).card:ℝ) ≤ η * P.card

theorem distortion_pos (B : ℕ) : 0 < distortion B := by unfold distortion; positivity

theorem Layout.precise (l : Layout P V Z E R L B ε η)
    (sep : separated P Z ω (distortion B)) : Precision P (project ω Z) E R L := by
  refine ⟨l.terminal,?_⟩
  intro x hx y hy ne
  have nz : Z y ≠ Z x := fun e => ne (by simp only [project,e])
  apply le_of_mul_le_mul_left _ (distortion_pos B)
  linarith only [l.resolution x hx y hy nz,sep x hx y hy]

theorem Layout.parents (l : Layout P V Z E R L B ε η) (hv : V ⊆ P)
    (unit : ‖ω‖ ≤ 1) : ∀ x ∈ V, ∀ y ∈ V,
    terminalDisk P Z R L y = terminalDisk P Z R L x →
      |project ω Z y-project ω Z x| ≤ R L x := by
  intro x _ y hy e
  have m : y ∈ terminalDisk P Z R L y := mem_filter.mpr
    ⟨hv hy,by simpa using (l.cuts.pos _ le_rfl _ (hv hy)).le⟩
  rw [e] at m
  exact (projected_gap unit _ _ _).trans (mem_filter.mp m).2

theorem Layout.small (l : Layout P V Z E R L B ε η)
    (sep : separated P Z ω (distortion B)) (z : ι) (hz : z ∈ P) :
    (P.image (terminalDisk P Z R L)).card * ((cell P (project ω Z) (project ω Z z)).card:ℝ) ≤
      η * P.card := by
  refine le_trans ?_ (l.occupancy z hz)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  refine card_le_card fun x hx => ?_
  obtain ⟨hx,e⟩ := mem_cell.mp hx
  have ub := sep z hz x hx
  rw [e,sub_self,abs_zero,mul_zero] at ub
  exact mem_cell.mpr ⟨hx,sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ub (norm_nonneg _)))⟩

theorem Layout.drop (l : Layout P V Z E R L B ε η) (hv : V ⊆ P)
    (unit : ‖ω‖ ≤ 1) (sep : separated P Z ω (distortion B)) :
    ∀ i < L, ∀ x ∈ V, ((band P (project ω Z) (R (i+1) x) x).card:ℝ) ≤
      ε/2 * (band P (project ω Z) (R i x) x).card := by
  intro i hi x hx
  rw [l.cuts.band_eq (distortion_pos _) unit sep hi (hv hx),
    l.cuts.band_eq (distortion_pos _) unit sep hi.le (hv hx)]
  exact l.split i hi x hx

#print axioms Layout.drop
end Erdos657.Geometry.Tree
