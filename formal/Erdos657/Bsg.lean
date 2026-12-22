import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balog–Szemerédi–Gowers for a single set

Popular sums give a dense bipartite graph on two copies of the set. A
neighbourhood with few bad pairs contains a large subset in which each
difference has many representations using popular differences of popular sums.
-/

noncomputable section
namespace Erdos657.Lower

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

namespace Bsg

private def reps (U : Finset G) (f : G × G → G) (d : G) : ℝ :=
  ((U ×ˢ U).filter fun a => f a = d).card

omit [AddCommGroup G] in
private theorem mass (U D : Finset G) (f : G × G → G) :
    (∑ d ∈ D, reps U f d) ≤ (U.card : ℝ)^2 := by
  have h : (∑ d ∈ D, ((U ×ˢ U).filter fun a => f a = d).card) ≤ U.card ^ 2 := by
    rw [sum_card_fiberwise_eq_card_filter, sq, ← card_product]
    exact card_filter_le _ _
  unfold reps
  exact_mod_cast h

private def popular (U D : Finset G) (f : G × G → G) (n L : ℝ) :=
  D.filter fun d => n ≤ L * reps U f d

omit [AddCommGroup G] in
private theorem popular_card (U D : Finset G) (f : G × G → G) (n : ℝ)
    {L : ℝ} (hL : 0 ≤ L) :
    n * (popular U D f n L).card ≤ L * (U.card : ℝ)^2 := by
  let S := popular U D f n L
  calc
    _ = ∑ _d ∈ S, n := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ d ∈ S, L * reps U f d := sum_le_sum fun _ hd => (mem_filter.mp hd).2
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (mass U S f) hL

private def plus (a : G × G) := a.1 + a.2
private def minus (a : G × G) := a.1 - a.2

private theorem sum_reps (U : Finset G) :
    (addEnergy U U : ℝ) = ∑ y ∈ U, ∑ x ∈ U, reps U plus (y + x) := by
  have maps : ∀ a ∈ U ×ˢ U, plus a ∈ U + U := fun _ ha =>
    add_mem_add (mem_product.mp ha).1 (mem_product.mp ha).2
  have eq := sum_fiberwise_of_maps_to' maps (reps U plus)
  rw [sum_product] at eq
  refine Eq.trans ?_ eq
  rw [addEnergy_eq_sum_sq']
  simp only [Nat.cast_sum, Nat.cast_mul, sum_const, nsmul_eq_mul, reps, plus, sq]
  rfl

private theorem reps_le (U : Finset G) (d : G) : reps U plus d ≤ U.card := by
  unfold reps
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.fst (fun _ h => (mem_product.mp (mem_filter.mp h).1).1)
  rintro ⟨x,y⟩ h ⟨x',y'⟩ h' he
  change x = x' at he
  subst x'
  exact Prod.ext rfl (add_left_cancel ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm))

private def nbr (U S : Finset G) (y : G) := U.filter fun x => y + x ∈ S

/-- At least one pair in 2A has a popular sum. -/
private theorem dense {U : Finset G} {A : ℝ} (hu : U.Nonempty) (ha : 0 < A)
    (h : (U.card : ℝ)^3 ≤ A * addEnergy U U) :
    let S := popular U (U + U) plus U.card (2*A)
    (U.card : ℝ)^2 ≤ 2*A * ∑ y ∈ U, ((nbr U S y).card : ℝ) := by
  intro S
  have hn : (0 : ℝ) < U.card := by exact_mod_cast hu.card_pos
  have row (y : G) (hy : y ∈ U) :
      2*A * (∑ x ∈ U, reps U plus (y + x)) ≤
        (U.card : ℝ)^2 + ((nbr U S y).card : ℝ) * (2*A*U.card) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ x ∈ U, ((U.card : ℝ) + if y+x ∈ S then 2*A*U.card else 0) := by
        refine sum_le_sum fun x hx => ?_
        by_cases hp : y+x ∈ S
        · rw [if_pos hp]
          exact le_add_of_nonneg_of_le hn.le
            (mul_le_mul_of_nonneg_left (reps_le U _) (by positivity))
        · rw [if_neg hp, add_zero]
          exact le_of_not_ge fun he => hp (mem_filter.mpr ⟨add_mem_add hy hx, he⟩)
      _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, sum_const,
        nsmul_eq_mul, nsmul_eq_mul, sq]; rfl
  have hs := sum_le_sum row
  rw [← mul_sum, ← sum_reps, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul] at hs
  apply le_of_mul_le_mul_left _ hn
  linarith only [hs, h]

private def bad (W T : Finset G) (x : G) := W.filter fun z => x-z ∉ T

private def badPairs (W T : Finset G) : ℝ := ∑ x ∈ W, ((bad W T x).card : ℝ)

/-- Each bad pair lies in few neighbourhoods. The common translate gives
an injection into representations of its difference using two members of S. -/
private theorem few_bad (U S : Finset G) {B : ℝ} (hb : 0 < B) :
    let T := popular S (U - U) minus U.card B
    B * (∑ y ∈ U, badPairs (nbr U S y) T) ≤ (U.card : ℝ)^3 := by
  intro T
  let common (x z y : G) := y+x ∈ S ∧ y+z ∈ S ∧ x-z ∉ T
  have row (y : G) : badPairs (nbr U S y) T =
      ∑ x ∈ U, ∑ z ∈ U, if common x z y then (1 : ℝ) else 0 := by
    unfold badPairs nbr
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : y+x ∈ S <;> simp [bad, common, hx, filter_filter]
  have pair (x : G) (hx : x ∈ U) (z : G) (hz : z ∈ U) :
      B * (∑ y ∈ U, if common x z y then (1 : ℝ) else 0) ≤ U.card := by
    by_cases good : x-z ∈ T
    · simp [common, good]
    have low : B * reps S minus (x-z) ≤ U.card :=
      le_of_not_ge fun h => good (mem_filter.mpr ⟨sub_mem_sub hx hz, h⟩)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hb.le) low
    rw [sum_boole]
    unfold reps
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun y => (y+x, y+z))
    · intro y hy
      obtain ⟨h₁, h₂, _⟩ := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h₁, h₂⟩, add_sub_add_left_eq_sub _ _ _⟩
    · intro a _ b _ hab
      exact add_right_cancel (congrArg Prod.fst hab)
  simp_rw [row]
  rw [sum_comm, mul_sum]
  calc
    _ ≤ ∑ _x ∈ U, ∑ _z ∈ U, (U.card : ℝ) := by
      refine sum_le_sum fun x hx => ?_
      rw [sum_comm, mul_sum]
      exact sum_le_sum (pair x hx)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

/-- Averaging with a penalty for bad pairs retains both density and quality. -/
private theorem choose_nbr {U S T : Finset G} {L : ℝ} (hu : U.Nonempty) (hl : 0 < L)
    (edges : 2 * (U.card : ℝ)^2 ≤ L * ∑ y ∈ U, ((nbr U S y).card : ℝ))
    (few : 8 * L^2 * (∑ y ∈ U, badPairs (nbr U S y) T) ≤ (U.card : ℝ)^3) :
    ∃ W ⊆ U, (U.card : ℝ) ≤ L * W.card ∧ 8 * badPairs W T ≤ (W.card : ℝ)^2 := by
  have hn : (0 : ℝ) < U.card := by exact_mod_cast hu.card_pos
  have hsum : (∑ y ∈ U, ((U.card : ℝ)^2 + 8 * L^2 * badPairs (nbr U S y) T)) ≤
      ∑ y ∈ U, L * U.card * ((nbr U S y).card : ℝ) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum]
    linarith only [few, mul_le_mul_of_nonneg_left edges hn.le]
  obtain ⟨y, _, h⟩ := exists_le_of_sum_le hu hsum
  let W := nbr U S y
  have hnw : (U.card : ℝ) ≤ L * W.card := by
    apply le_of_mul_le_mul_left _ hn
    have hbad : 0 ≤ badPairs W T := sum_nonneg fun _ _ => Nat.cast_nonneg _
    change (U.card : ℝ)^2 + 8 * L^2 * badPairs W T ≤ L * U.card * W.card at h
    linarith only [h, mul_nonneg (show 0 ≤ 8 * L^2 by positivity) hbad]
  refine ⟨W, filter_subset _ _, hnw, ?_⟩
  apply le_of_mul_le_mul_left _ (pow_pos hl 2)
  change (U.card : ℝ)^2 + 8 * L^2 * badPairs W T ≤ L * U.card * W.card at h
  have cmp := mul_le_mul_of_nonneg_left hnw (show 0 ≤ L * W.card by positivity)
  linarith only [h, cmp, sq_nonneg (U.card : ℝ)]

private theorem prune {W T : Finset G} (hw : (0 : ℝ) < W.card)
    (h : 8 * badPairs W T ≤ (W.card : ℝ)^2) :
    ∃ V ⊆ W, (W.card : ℝ) ≤ 2 * V.card ∧ ∀ x ∈ V, 4 * (bad W T x).card ≤ W.card := by
  let V := W.filter fun x => 4 * (bad W T x).card ≤ W.card
  have hs : V ⊆ W := filter_subset _ _
  refine ⟨V, hs, ?_, fun _ hx => (mem_filter.mp hx).2⟩
  have row (x : G) (hx : x ∈ W) : (W.card : ℝ) ≤
      4 * ((bad W T x).card : ℝ) + if x ∈ V then (W.card : ℝ) else 0 := by
    by_cases hv : x ∈ V
    · rw [if_pos hv]; exact le_add_of_nonneg_left (by positivity)
    · have he : W.card ≤ 4 * (bad W T x).card :=
        le_of_not_ge fun he => hv (mem_filter.mpr ⟨hx, he⟩)
      rw [if_neg hv, add_zero]
      exact_mod_cast he
  have hv : W.filter (fun x => x ∈ V) = V := by
    ext x
    exact mem_filter.trans ⟨And.right, fun hx => ⟨hs hx, hx⟩⟩
  have total := sum_le_sum row
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← sum_filter, hv,
    sum_const, nsmul_eq_mul] at total
  apply le_of_mul_le_mul_left _ hw
  unfold badPairs at h
  linarith only [total, h]

/-- Any two retained vertices have at least half of W as good intermediates. -/
private theorem differences {V W T : Finset G}
    (hv : ∀ x ∈ V, 4 * (bad W T x).card ≤ W.card) :
    (W.card : ℝ) * (V - V).card ≤ 2 * (T.card : ℝ)^2 := by
  have pair (d : G) (hd : d ∈ V - V) : (W.card : ℝ) ≤ 2 * reps T minus d := by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hd
    let Z := (W \ bad W T x) \ bad W T y
    have many : W.card ≤ 2 * Z.card := by
      have h₁ : W.card ≤ (W \ bad W T x).card + (bad W T x).card :=
        card_le_card_sdiff_add_card
      have h₂ : (W \ bad W T x).card ≤ Z.card + (bad W T y).card :=
        card_le_card_sdiff_add_card
      have h₃ := hv x hx
      have h₄ := hv y hy
      omega
    have rep : (Z.card : ℝ) ≤ reps T minus (x-y) := by
      unfold reps
      apply Nat.cast_le.mpr
      apply card_le_card_of_injOn (fun z => (x-z, y-z))
      · intro z hz
        obtain ⟨hz', hyz⟩ := mem_sdiff.mp hz
        obtain ⟨hw, hxz⟩ := mem_sdiff.mp hz'
        have good (u : G) (hu : z ∉ bad W T u) : u-z ∈ T :=
          Classical.byContradiction fun hn => hu (mem_filter.mpr ⟨hw, hn⟩)
        exact mem_filter.mpr ⟨mem_product.mpr ⟨good x hxz, good y hyz⟩,
          sub_sub_sub_cancel_right _ _ _⟩
      · intro a _ b _ hab
        exact sub_right_inj.mp (congrArg Prod.fst hab)
    exact le_trans (by exact_mod_cast many) (mul_le_mul_of_nonneg_left rep (by norm_num))
  have s := sum_le_sum pair
  rw [sum_const, nsmul_eq_mul, mul_comm, ← mul_sum] at s
  exact s.trans (mul_le_mul_of_nonneg_left (mass T (V - V) minus) (by norm_num))

end Bsg

open Bsg

/-- Large additive energy forces a large subset with polynomially bounded
difference set. No integrality hypothesis on the energy loss A is needed. -/
theorem bsg {U : Finset G} {A : ℝ} (hu : U.Nonempty) (ha : 0 < A)
    (h : (U.card : ℝ)^3 ≤ A * addEnergy U U) :
    ∃ V ⊆ U, (U.card : ℝ) ≤ (8*A) * V.card ∧
      ((V - V).card : ℝ) ≤ (8*A)^9 * U.card := by
  let L := 4*A
  let S := popular U (U+U) plus U.card (2*A)
  let T := popular S (U-U) minus U.card (8*L^2)
  have hn : (0 : ℝ) < U.card := by exact_mod_cast hu.card_pos
  have hl : 0 < L := by unfold L; positivity
  have hs : (S.card : ℝ) ≤ L * U.card := by
    apply le_of_mul_le_mul_left _ hn
    have h₁ : (U.card : ℝ) * S.card ≤ 2*A * (U.card : ℝ)^2 :=
      popular_card U (U+U) plus _ (by positivity)
    unfold L
    linarith only [h₁, mul_pos ha (pow_pos hn 2)]
  have ht : (T.card : ℝ) ≤ 8 * L^4 * U.card := by
    apply le_of_mul_le_mul_left _ hn
    calc
      _ ≤ 8 * L^2 * (S.card : ℝ)^2 := popular_card S (U-U) minus _ (by positivity)
      _ ≤ 8 * L^2 * (L * U.card)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2) (by positivity)
      _ = _ := by ring
  have he : 2 * (U.card : ℝ)^2 ≤ L * ∑ y ∈ U, ((nbr U S y).card : ℝ) := by
    have he' : (U.card : ℝ)^2 ≤ 2*A * ∑ y ∈ U, ((nbr U S y).card : ℝ) := dense hu ha h
    unfold L
    linarith only [he']
  obtain ⟨W, hw, hnw, few⟩ := choose_nbr hu hl he (few_bad U S (B := 8*L^2) (by positivity))
  have hw' : (0 : ℝ) < W.card := pos_of_mul_pos_right (hn.trans_le hnw) hl.le
  obtain ⟨V, hv, hwv, good⟩ := prune hw' few
  refine ⟨V, hv.trans hw, hnw.trans ?_, ?_⟩
  · calc
      _ ≤ L * (2 * V.card) := mul_le_mul_of_nonneg_left hwv hl.le
      _ = _ := by unfold L; ring
  · apply le_of_mul_le_mul_left _ hn
    calc
      _ ≤ L * W.card * ((V-V).card : ℝ) :=
        mul_le_mul_of_nonneg_right hnw (by positivity)
      _ = L * (W.card * ((V-V).card : ℝ)) := mul_assoc _ _ _
      _ ≤ L * (2 * (T.card : ℝ)^2) := mul_le_mul_of_nonneg_left (differences good) hl.le
      _ ≤ L * (2 * (8 * L^4 * U.card)^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) ht 2) (by norm_num)) hl.le
      _ ≤ _ := by
        unfold L
        linarith only [show 0 ≤ A^9 * (U.card : ℝ)^2 by positivity]

end Erdos657.Lower
