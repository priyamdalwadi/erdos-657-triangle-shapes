import Erdos657.Packing

/-!
# Simultaneous selection of five array statistics

A single subfamily has small centered subsums for both coordinates, their
squared norms and their product. Each statistic is recentered on that
subfamily. The two coordinate bounds also control the absolute Gram masses.
-/

namespace Erdos657.Geometry
open Finset Derivative Packing
open scoped Classical

structure Selected {ι : Type} (U : Finset ι) (I : Finset (ι → Vec)) (δ : ℝ) : Prop where
  fst : Small U I (noise I first) (δ * I.card * U.card)
  snd : Small U I (noise I second) (δ * I.card * U.card)
  sqFst : Small U I (noise I (fun X x => ((‖(X x).1‖^2 : ℝ) : ℂ))) (δ * I.card * U.card)
  sqSnd : Small U I (noise I (fun X x => ((‖(X x).2‖^2 : ℝ) : ℂ))) (δ * I.card * U.card)
  prod : Small U I (noise I (fun X x => (X x).1 * (X x).2)) (δ * I.card * U.card)

theorem select_five {R δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ {ι : Type} (U : Finset ι) (S : Finset (ι → Vec)), U.Nonempty → N ≤ S.card →
      (∀ X ∈ S, Core.Normalized U R X) →
      ∃ I ⊆ S, 2 ≤ I.card ∧ Selected U I δ := by
  obtain ⟨N,h⟩ := extract_small (R := R^2) (univ : Finset (Fin 5)) hδ (show 0 < 2 by decide)
  refine ⟨N,?_⟩
  intro ι U S hu hs hn
  let a : Fin 5 → (ι → Vec) → ι → ℂ := fun j =>
    match j.val with
    | 0 => first
    | 1 => second
    | 2 => fun X x => ((‖(X x).1‖^2 : ℝ) : ℂ)
    | 3 => fun X x => ((‖(X x).2‖^2 : ℝ) : ℂ)
    | _ => fun X x => (X x).1 * (X x).2
  have h₀ : 0 ≤ R := zero_le_one.trans hR
  have h₂ : R ≤ R^2 := by rw [sq]; exact le_mul_of_one_le_right h₀ hR
  have ha : ∀ j ∈ (univ : Finset (Fin 5)), ∀ X ∈ S, ∀ x ∈ U, ‖a j X x‖ ≤ R^2 := by
    intro j _ X hX x hx
    obtain ⟨f,g⟩ := (hn X hX).2.2.2.2 x hx
    fin_cases j
    · exact f.trans h₂
    · exact g.trans h₂
    · change ‖((‖(X x).1‖^2 : ℝ) : ℂ)‖ ≤ R^2
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact (sq_le_sq₀ (norm_nonneg _) h₀).mpr f
    · change ‖((‖(X x).2‖^2 : ℝ) : ℂ)‖ ≤ R^2
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact (sq_le_sq₀ (norm_nonneg _) h₀).mpr g
    · change ‖(X x).1 * (X x).2‖ ≤ R^2
      rw [norm_mul, sq]
      exact mul_le_mul f g (norm_nonneg _) h₀
  obtain ⟨I,hi,hi₂,small⟩ := h U S a hu hs ha
  exact ⟨I,hi,hi₂,small 0 (mem_univ _),small 1 (mem_univ _),small 2 (mem_univ _),
    small 3 (mem_univ _),small 4 (mem_univ _)⟩

variable {ι : Type} {U : Finset ι} {I : Finset (ι → Vec)} {δ ε R : ℝ}

theorem Selected.mono (h : Selected U I δ) (hle : δ ≤ ε) : Selected U I ε := by
  have b : δ * I.card * U.card ≤ ε * I.card * U.card :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  exact ⟨fun S hs => (h.fst S hs).trans b, fun S hs => (h.snd S hs).trans b,
    fun S hs => (h.sqFst S hs).trans b, fun S hs => (h.sqSnd S hs).trans b,
    fun S hs => (h.prod S hs).trans b⟩

private theorem coordinate_mass {f : (ι → Vec) → ι → ℂ}
    (h : Small U I (noise I f) (δ * I.card * U.card)) (hR : 0 ≤ R)
    (hf : ∀ X ∈ I, ∀ x ∈ U, ‖f X x‖ ≤ R) :
    mass U I (noise I f) ≤ 8 * R * δ * I.card * (U.card : ℝ)^2 := by
  have b (X : ι → Vec) (hX : X ∈ I) (x : ι) (hx : x ∈ U) : ‖noise I f X x‖ ≤ 2 * R :=
    noise_norm hR (fun Y hY => hf Y hY x hx) X hX
  refine (h.gram_mass (by positivity) b).trans_eq ?_
  ring

theorem Selected.mass_fst (h : Selected U I δ) (hR : 0 ≤ R)
    (hn : ∀ X ∈ I, Core.Normalized U R X) :
    mass U I (noise I first) ≤ 8 * R * δ * I.card * (U.card : ℝ)^2 :=
  coordinate_mass h.fst hR (fun X hX x hx => ((hn X hX).2.2.2.2 x hx).1)

theorem Selected.mass_snd (h : Selected U I δ) (hR : 0 ≤ R)
    (hn : ∀ X ∈ I, Core.Normalized U R X) :
    mass U I (noise I second) ≤ 8 * R * δ * I.card * (U.card : ℝ)^2 :=
  coordinate_mass h.snd hR (fun X hX x hx => ((hn X hX).2.2.2.2 x hx).2)

theorem Selected.masses (h : Selected U I δ) (hR : 0 ≤ R)
    (hn : ∀ X ∈ I, Core.Normalized U R X) :
    mass U I (noise I first) ≤ 8 * R * δ * I.card * (U.card : ℝ)^2 ∧
    mass U I (noise I second) ≤ 8 * R * δ * I.card * (U.card : ℝ)^2 :=
  ⟨h.mass_fst hR hn,h.mass_snd hR hn⟩

end Erdos657.Geometry
