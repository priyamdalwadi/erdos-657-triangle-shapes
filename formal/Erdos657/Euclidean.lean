import Erdos657.Reduction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FinCases

/-!
# The conditional reduction in the Euclidean plane

Ordinary distances on ordered pairs of distinct sites give exactly the
same count as the positive squared distances of the Cartesian model.
The three hypotheses of `Reduction.conditional_planar` remain explicit.
-/

namespace Erdos657.Euclidean

open Finset Filter

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- All distances from each pin are distinct, including the distance zero
to the pin itself. -/
def Proper (P : Finset Plane) : Prop :=
  ∀ x ∈ P, Set.InjOn (dist x) (P : Set Plane)

/-- Distinct positive distances, counted once regardless of orientation. -/
noncomputable def distances (P : Finset Plane) : Finset ℝ :=
  P.offDiag.image (fun e => dist e.1 e.2)

def coords (x : Plane) : ℝ × ℝ := (x 0, x 1)

theorem coords_injective : Function.Injective coords := by
  intro x y h
  apply PiLp.ext
  intro i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

noncomputable def cartesian (P : Finset Plane) : Finset (ℝ × ℝ) := P.image coords

@[simp] theorem card_cartesian (P : Finset Plane) : (cartesian P).card = P.card :=
  card_image_of_injective _ coords_injective

theorem sq_sub_coords (x y : Plane) :
    Heron.sq (coords x - coords y) = dist x y ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

/-- The pin itself adds no collision, so excluding it in the Cartesian
definition has no effect. -/
theorem proper_iff (P : Finset Plane) : Proper P ↔ Reduction.Proper (cartesian P) := by
  constructor
  · intro hp a ha b hb c hc _ _ heq
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
    rw [sq_sub_coords, sq_sub_coords, dist_comm y x, dist_comm z x,
      sq_eq_sq₀ dist_nonneg dist_nonneg] at heq
    exact congrArg coords (hp x hx hy hz heq)
  · intro hp x hx y hy z hz heq
    change dist x y = dist x z at heq
    by_cases hxy : x = y
    · subst y
      rw [dist_self] at heq
      exact dist_eq_zero.mp heq.symm
    by_cases hxz : x = z
    · subst z
      rw [dist_self] at heq
      exact (dist_eq_zero.mp heq).symm
    apply coords_injective
    refine hp _ (mem_image_of_mem coords hx) _ (mem_image_of_mem coords hy)
      _ (mem_image_of_mem coords hz) (coords_injective.ne hxy) (coords_injective.ne hxz) ?_
    rw [sq_sub_coords, sq_sub_coords, dist_comm y x, dist_comm z x, heq]

theorem squared_distances (P : Finset Plane) :
    Shapes.distances (cartesian P) = (distances P).image (fun d => d ^ 2) := by
  ext r
  constructor
  · intro hr
    obtain ⟨hn, hpair⟩ := mem_erase.mp hr
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hpair
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    have hxy : x ≠ y := by
      intro heq
      subst y
      exact hn (by simp [Heron.sq])
    exact mem_image.mpr ⟨dist x y,
      mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩,
      (sq_sub_coords x y).symm⟩
  · intro hr
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hr
    obtain ⟨⟨x, y⟩, he, rfl⟩ := mem_image.mp hd
    obtain ⟨hx, hy, hxy⟩ := mem_offDiag.mp he
    refine mem_erase.mpr ⟨pow_ne_zero _ (dist_ne_zero.mpr hxy), ?_⟩
    exact mem_image.mpr ⟨(coords x, coords y), mem_product.mpr
      ⟨mem_image_of_mem coords hx, mem_image_of_mem coords hy⟩, sq_sub_coords x y⟩

theorem card_distances (P : Finset Plane) :
    (Shapes.distances (cartesian P)).card = (distances P).card := by
  rw [squared_distances, card_image_iff]
  intro r hr s hs h
  obtain ⟨e, _, rfl⟩ := mem_image.mp hr
  obtain ⟨f, _, rfl⟩ := mem_image.mp hs
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp h

def Divergence : Prop :=
  ∀ C : ℕ, ∃ n₀ : ℕ, ∀ P : Finset Plane, n₀ ≤ P.card → Proper P →
    C * P.card < (distances P).card

theorem of_cartesian (h : Reduction.PlanarDivergence) : Divergence := by
  intro C
  obtain ⟨n₀, hC⟩ := h C
  refine ⟨n₀, fun P hn hp => ?_⟩
  simpa only [card_cartesian, card_distances] using
    hC (cartesian P) (by simpa using hn) ((proper_iff P).mp hp)

/-- A single nondecreasing multiplier for every configuration size,
including zero and one, where the distance set is empty. -/
def Multiplier : Prop :=
  ∃ f : ℕ → ℝ, Monotone f ∧ Tendsto f atTop atTop ∧
    ∀ P : Finset Plane, Proper P → (P.card : ℝ) * f P.card ≤ (distances P).card

/-- Among integers at most `n`, take the largest one whose threshold has
already been reached, or zero if none has. No effective thresholds are
required. -/
theorem multiplier_of_divergence (h : Divergence) : Multiplier := by
  let threshold (c : ℕ) := (h c).choose
  let g (n : ℕ) := Nat.findGreatest (fun c => c = 0 ∨ threshold c ≤ n) n
  refine ⟨fun n => (g n : ℝ), ?_, ?_, ?_⟩
  · intro m n hmn
    apply Nat.cast_le.mpr
    exact Nat.findGreatest_mono (P := fun c => c = 0 ∨ threshold c ≤ m)
      (Q := fun c => c = 0 ∨ threshold c ≤ n)
      (fun _ hc => hc.imp_right (fun hcm => hcm.trans hmn)) hmn
  · apply tendsto_atTop_atTop.mpr
    intro b
    obtain ⟨c, hc⟩ := exists_nat_gt b
    refine ⟨max c (threshold c), fun n hn => hc.le.trans ?_⟩
    exact Nat.cast_le.mpr (Nat.le_findGreatest (P := fun c => c = 0 ∨ threshold c ≤ n)
      (le_of_max_le_left hn)
      (.inr (le_of_max_le_right hn)))
  · intro P hp
    have hbound : P.card * g P.card ≤ (distances P).card := by
      have hg : g P.card = 0 ∨ threshold (g P.card) ≤ P.card :=
        Nat.findGreatest_spec (P := fun c => c = 0 ∨ threshold c ≤ P.card)
          (Nat.zero_le _) (.inl rfl)
      rcases hg with hzero | hlarge
      · simp [hzero]
      · rw [Nat.mul_comm]
        exact ((h (g P.card)).choose_spec P hlarge hp).le
    simpa only [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hbound

theorem conditional_divergence (core : Reduction.CoreReduction)
    (arith : Reduction.SquareUniformity) (many : Reduction.ManyShapes) : Divergence :=
  of_cartesian (Reduction.conditional_planar core arith many)

theorem conditional_multiplier (core : Reduction.CoreReduction)
    (arith : Reduction.SquareUniformity) (many : Reduction.ManyShapes) : Multiplier :=
  multiplier_of_divergence (conditional_divergence core arith many)

end Erdos657.Euclidean
