import Erdos657.VelocityStress
import Erdos657.SmallDifference
import Mathlib.Tactic.LinearCombination

/-!
# Exact affine velocities

On any sufficiently large piece with linearly many ambient distances,
an affine velocity preserving the comparisons exactly is diagonal
plus a translation. The normalization may take place on a different set.
No variance or neighborhood assumptions are needed.

Indeed one nonzero off-diagonal entry would leave at most four possible
first-coordinate displacements per distance class. But that coordinate
is an injective, progression-free image of the original sites.
-/

namespace Erdos657.Velocity
open Finset Derivative Rigidity SmallDifference
open scoped Classical Pointwise ComplexConjugate
noncomputable section

variable {ι : Type*} {U : Finset ι} {X V : ι → Vec}

def AffineOn (U : Finset ι) (X V : ι → Vec) (a b t : Vec) : Prop :=
  ∀ i ∈ U, V i = (a.1 * (X i).1 + b.1 * (X i).2 + t.1,
                  a.2 * (X i).2 + b.2 * (X i).1 + t.2)

theorem affine_variation {a b t : Vec} (h : AffineOn U X V a b t)
    {i j : ι} (hi : i ∈ U) (hj : j ∈ U) :
    variation X V i j = (a.1 + a.2) * lengthSq X i j +
      (b.1 * ((X i).2 - (X j).2) ^ 2 + b.2 * ((X i).1 - (X j).1) ^ 2) := by
  simp only [variation, h i hi, h j hj, lengthSq, distSq]
  ring

private theorem two_squares {x y z w b c : ℂ}
    (hbc : b ≠ 0 ∨ c ≠ 0) (hd : x * y = z * w)
    (hx : y = 0 → x = 0) (hz : w = 0 → z = 0)
    (h : b * y ^ 2 + c * x ^ 2 = b * w ^ 2 + c * z ^ 2) :
    x ^ 2 = z ^ 2 ∨ x ^ 2 = b * w ^ 2 / c := by
  have hp := congrArg (fun u : ℂ => u ^ 2) hd
  by_cases hc : c = 0
  · have hb := hbc.resolve_right (not_not.mpr hc)
    rw [hc, zero_mul, zero_mul, add_zero, add_zero] at h
    have hy := mul_left_cancel₀ hb h
    left
    by_cases hw : w = 0
    · have hy' : y = 0 := by rw [hw, zero_pow (two_ne_zero), sq_eq_zero_iff] at hy; exact hy
      rw [hx hy', hz hw]
    rw [mul_pow, mul_pow, hy] at hp
    exact mul_right_cancel₀ (pow_ne_zero _ hw) hp
  have he : (x ^ 2 - z ^ 2) * (c * x ^ 2 - b * w ^ 2) = 0 := by
    linear_combination x ^ 2 * h - b * hp
  rcases mul_eq_zero.mp he with he | he
  · exact Or.inl (sub_eq_zero.mp he)
  · exact Or.inr ((eq_div_iff hc).mpr ((mul_comm _ _).trans (sub_eq_zero.mp he)))

section Counting

variable {d : ι → ι → ℝ}

/-- A nontrivial affine shear with exact comparisons bounds the difference
set by four times the number of labels, including zero. -/
theorem small_of_shear (S : Finset ℝ) (hS : ∀ i ∈ U, ∀ j ∈ U, d i j ∈ S)
    (hD : ∀ i j k l, d i j = d k l → lengthSq X i j = lengthSq X k l)
    (hy : Function.Injective (fun i => (X i).2))
    {a b t : Vec} (ha : AffineOn U X V a b t) (hb : b ≠ 0)
    (hdef : Defect U d X V 0) :
    let A := U.image fun i => (X i).1
    (A - A).card ≤ 4 * S.card := by
  intro A
  let sqx (p : ι × ι) := ((X p.1).1 - (X p.2).1) ^ 2
  let T (r : ℝ) := (fiber U d r).image sqx
  have hzero (i j : ι) (h : (X i).2 - (X j).2 = 0) : (X i).1 - (X j).1 = 0 := by
    rw [hy (sub_eq_zero.mp h), sub_self]
  have hbc : b.1 ≠ 0 ∨ b.2 ≠ 0 := by
    by_contra! h
    exact hb (Prod.ext h.1 h.2)
  have ht (r : ℝ) : (T r).card ≤ 2 := by
    rcases (fiber U d r).eq_empty_or_nonempty with h | ⟨⟨k,l⟩, hp⟩
    · simp [T, h]
    obtain ⟨hk, hl⟩ := mem_product.mp (mem_filter.mp hp).1
    have sub : T r ⊆ {sqx (k,l), b.1 * ((X k).2 - (X l).2) ^ 2 / b.2} := by
      intro u hu
      obtain ⟨⟨i,j⟩, hq, rfl⟩ := mem_image.mp hu
      obtain ⟨hi, hj⟩ := mem_product.mp (mem_filter.mp hq).1
      have he : d i j = d k l := (mem_filter.mp hq).2.trans (mem_filter.mp hp).2.symm
      have hh := sub_eq_zero.mp (norm_le_zero_iff.mp (hdef i hi j hj k hk l hl he))
      rw [affine_variation ha hi hj, affine_variation ha hk hl, hD i j k l he] at hh
      rw [mem_insert, mem_singleton]
      exact two_squares hbc (hD i j k l he) (hzero i j) (hzero k l) (add_left_cancel hh)
    exact (card_le_card sub).trans card_le_two
  have hsub (x : ℂ) (hx : x ∈ A - A) : x ^ 2 ∈ S.biUnion T := by
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    refine mem_biUnion.mpr ⟨d i j, hS i hi j hj, ?_⟩
    exact mem_image.mpr ⟨(i,j), mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩, rfl⟩, rfl⟩
  have ht' : (S.biUnion T).card ≤ S.card * 2 := by
    refine card_biUnion_le.trans ?_
    simpa using sum_le_sum (s := S) (fun r _ => ht r)
  exact (card_le_twice _ _ hsub).trans ((Nat.mul_le_mul_left 2 ht').trans_eq (by ring))

end Counting

section Planar

variable {G P : Finset Core.Point} {o e : G} {W : Finset G}

private theorem raw_conj {Q : ι → Core.Point} (i : ι) :
    (Core.SplitField Q).val (Core.split Q i).2 =
      conj ((Core.SplitField Q).val (Core.split Q i).1) := by
  simp [Core.split, toSplit, Core.complexify, sub_eq_add_neg]

private theorem split_progression {Q : ι → Core.Point} {i j k : ι}
    (h : (Core.split Q i).1 + (Core.split Q k).1 =
      (Core.split Q j).1 + (Core.split Q j).1) :
    label Q j i = label Q j k := by
  have hv : Function.Injective (Core.SplitField Q).val := (Core.SplitField Q).val.injective
  have h' : (Core.split Q i).2 + (Core.split Q k).2 =
      (Core.split Q j).2 + (Core.split Q j).2 := by
    apply hv
    simp only [map_add, raw_conj]
    simpa only [map_add] using congrArg (fun z => conj ((Core.SplitField Q).val z)) h
  have h₁ : (Core.split Q j).1 - (Core.split Q i).1 =
      -((Core.split Q j).1 - (Core.split Q k).1) := by linear_combination -h
  have h₂ : (Core.split Q j).2 - (Core.split Q i).2 =
      -((Core.split Q j).2 - (Core.split Q k).2) := by linear_combination -h'
  rw [label, label, distSq, distSq, h₁, h₂, neg_mul_neg]

theorem projected_free (hp : Reduction.Proper P) (hG : G ⊆ P) (he : e ≠ o)
    (f : Core.Image (Core.array o e)) (s t : Vec) :
    Free (W.image fun i => (Core.row (Core.array o e) f s t i).1) := by
  let Q := Core.array o e
  intro x hx y hy z hz hsum
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := mem_image.mp hy
  obtain ⟨k, _, rfl⟩ := mem_image.mp hz
  by_cases hs : s.1 = 0
  · simp [Core.row, Rigidity.normalize, hs]
  have hr : (Core.split Q i).1 + (Core.split Q k).1 =
      (Core.split Q j).1 + (Core.split Q j).1 := by
    apply f.injective
    apply mul_left_cancel₀ hs
    rw [map_add, map_add]
    change s.1 * f (Core.split Q i).1 + t.1 + (s.1 * f (Core.split Q k).1 + t.1) =
      s.1 * f (Core.split Q j).1 + t.1 + (s.1 * f (Core.split Q j).1 + t.1) at hsum
    linear_combination hsum
  have hd := (Core.split_eq he j i j k).mp (split_progression hr)
  have hik : i = k := Subtype.ext (Core.pin_inj hp (hG j.2) (hG i.2) (hG k.2) hd)
  rw [← hik] at hsum
  linear_combination hsum / 2

private theorem chart_injective {X : G → Vec}
    (hD : ∀ i j k l, lengthSq X i j = lengthSq X k l ↔ Core.d i j = Core.d k l) :
    Function.Injective (fun i => (X i).1) ∧ Function.Injective (fun i => (X i).2) := by
  have h (i j : G) (hl : lengthSq X i j = lengthSq X i i) : i = j := by
    have h' := (hD i j i i).mp hl
    rw [Core.d_self] at h'
    exact Subtype.ext (by_contra fun hn => Core.d_ne hn h')
  constructor
  · intro i j heq
    exact h i j (by simp [lengthSq, distSq, heq])
  · intro i j heq
    exact h i j (by simp [lengthSq, distSq, heq])

/-- Exact preservation of the comparisons on any large affine piece
forces both off-diagonal coefficients to vanish. -/
theorem no_affine_shear (C : ℕ) :
    ∃ N : ℕ, ∀ P : Finset Core.Point, Reduction.Proper P →
    ∀ G ⊆ P, ∀ o e : G, e ≠ o →
    ∀ W : Finset G, N ≤ W.card → (Shapes.distances P).card ≤ C * W.card →
    let Q := Core.array o e
    ∀ (f : Core.Image Q) (s t : Vec) (T : Finset G) (R : ℝ) (V : G → Vec) (a b u : Vec),
    let X := Core.row Q f s t
    T.Nonempty → Core.Normalized T R X → AffineOn W X V a b u →
    Defect W (label Q) X V 0 → b = 0 := by
  obtain ⟨N, hN⟩ := large_difference (K := ℂ) (4 * (C + 1))
  refine ⟨N + 1, ?_⟩
  intro P hp G hG o e he W hw hD Q f s t T R V a b u X hne hx ha hd
  by_contra hb
  let D (i j : G) := Core.d i j
  have heq (i j k l : G) : lengthSq X i j = lengthSq X k l ↔ D i j = D k l :=
    (row_partition hne hx i j k l).trans (Core.split_eq he i j k l)
  obtain ⟨hi, hj⟩ := chart_injective heq
  let S := insert 0 (Shapes.distances P)
  have hS (i : G) (_ : i ∈ W) (j : G) (_ : j ∈ W) : D i j ∈ S := by
    by_cases hz : D i j = 0
    · exact mem_insert.mpr (.inl hz)
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨hz, mem_image.mpr
      ⟨(i.val, j.val), mem_product.mpr ⟨hG i.2, hG j.2⟩, rfl⟩⟩))
  have hdef : Defect W D X V 0 := fun i hi j hj k hk l hl h =>
    hd i hi j hj k hk l hl ((Core.split_eq he i j k l).mpr h)
  let A := W.image fun i => (X i).1
  have hc : A.card = W.card := card_image_of_injective _ hi
  have hsmall : (A - A).card ≤ 4 * S.card :=
    small_of_shear S hS (fun i j k l => (heq i j k l).mpr) hj ha hb hdef
  have hbig := hN A (by omega) (projected_free hp hG he f s t)
  rw [hc, show 4 * (C + 1) * W.card = 4 * (C * W.card) + 4 * W.card by ring] at hbig
  have hcS : S.card ≤ (Shapes.distances P).card + 1 := card_insert_le _ _
  omega

/-- The exact, affine case of the one-array estimate. The number of
ambient distances is compared directly with the chart size. -/
theorem affine_exact_rigidity (C : ℕ) :
    ∃ N : ℕ, ∀ P : Finset Core.Point, Reduction.Proper P →
    ∀ G ⊆ P, ∀ o e : G, e ≠ o →
    ∀ W : Finset G, N ≤ W.card → (Shapes.distances P).card ≤ C * W.card →
    let Q := Core.array o e
    ∀ (f : Core.Image Q) (s t : Vec) (R α κ : ℝ) (V : G → Vec) (a b u : Vec),
    let X := Core.row Q f s t
    0 < κ → Core.Normalized W R X → Regular W Q X α κ →
    AffineOn W X V a b u → Perturb.Centered W V → Perturb.Orthogonal W X V →
    meanEnergy W V = 1 → ¬ Defect W (label Q) X V 0 := by
  obtain ⟨N,hN⟩ := no_affine_shear C
  refine ⟨N+1, ?_⟩
  intro P hp G hG o e he W hw hD Q f s t R α κ V a b u X hκ hx hreg ha hv ho hu hd
  have hn : W.Nonempty := card_pos.mp (by omega)
  have hb : b = 0 := hN P hp G hG o e he W (by omega) hD f s t W R V a b u hn hx ha hd
  subst b
  have hlo := distance_from_scaling hκ ⟨hx.1, hx.2.1⟩ hv
    (regular_coercive hn hκ hreg) ho (a.1 + a.2)
  have hp' : (0 : ℝ) < W.card := Nat.cast_pos.mpr (card_pos.mpr hn)
  have hzero : edgeEnergy W (fun i j => variation X V i j -
      (a.1 + a.2) * lengthSq X i j) = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    simp [affine_variation ha hi hj]
  rw [(div_eq_one_iff_eq hp'.ne').mp hu, hzero] at hlo
  exact (not_lt_of_ge hlo) (by positivity)

end Planar
end
end Erdos657.Velocity
