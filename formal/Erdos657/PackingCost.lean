import Erdos657.PackingProjection
import Erdos657.PackingNet

/-!
# The cost of a separated family of normalized arrays

A separated family with small column Gram kernels must have a
quantitatively nonzero two-coordinate interaction. All thresholds
are chosen before the sets and labels.
-/
namespace Erdos657.Packing
open Finset Derivative
open scoped Classical ComplexConjugate
noncomputable section

variable {ι J Λ : Type*} {U : Finset ι} {I : Finset J}
  {d : ι → ι → Λ} {D : Finset Λ} {C R τ ε : ℝ}

def budget (R τ : ℝ) := 10 * R ^ 2 + 2 * R ^ 6 / τ

theorem label_test {g : ι → ℂ} {u : J → ι → ℂ} {F : J → ι → ι → ℂ}
    (hd : ∀ x ∈ U, ∀ y ∈ U, d x y ∈ D) (pin : ∀ x ∈ U, Set.InjOn (d x) U)
    (hc : (D.card : ℝ) ≤ C * U.card)
    (hR : 0 < R) (ht : 0 < τ) (he : 0 < ε) (he' : 16 * C^2 * R^6 * ε ≤ τ^2)
    (hg : ∀ x ∈ U, ‖g x‖ ≤ R) (hm : mass U I u ≤ ε * I.card * (U.card : ℝ)^2)
    (hw : ∀ i ∈ I, ∃ w : Λ → ℂ, (∀ r ∈ D, ‖w r‖ ≤ 4 * R ^ 2) ∧
      ∀ x ∈ U, ∀ y ∈ U, F i x y = w (d x y)) :
    (∑ i ∈ I, ‖bil U (u i) g (F i)‖) ≤ τ * I.card * (U.card : ℝ)^2 := by
  choose! w hw' heq using hw
  have e : ∀ i ∈ I, bil U (u i) g (F i) =
      bil U (u i) g (fun x y => w i (d x y)) := by
    intro i hi
    exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => by rw [heq i hi x hx y hy]
  rw [sum_congr rfl (fun i hi => congrArg (‖·‖) (e i hi))]
  apply le_of_sq_le_sq _ (by positivity)
  refine (label_sq hd pin hR.le hg I u w hw').trans ?_
  have p := (Nat.cast_nonneg _).trans hc
  calc
    _ ≤ (C * U.card * (R ^ 2 * (ε * I.card * (U.card : ℝ)^2))) *
        (I.card * (C * U.card * (4 * R ^ 2)^2)) := by
      have q : 0 ≤ mass U I u := by unfold mass; positivity
      gcongr
    _ = (16 * C^2 * R^6 * ε) * ((I.card : ℝ) * (U.card : ℝ)^2)^2 := by ring
    _ ≤ τ^2 * ((I.card : ℝ) * (U.card : ℝ)^2)^2 :=
      mul_le_mul_of_nonneg_right he' (sq_nonneg _)
    _ = (τ * I.card * (U.card : ℝ)^2)^2 := by ring


theorem coordinate_bound {a b : J → ι → ℂ}
    (hd : ∀ x ∈ U, ∀ y ∈ U, d x y ∈ D) (pin : ∀ x ∈ U, Set.InjOn (d x) U)
    (hc : (D.card : ℝ) ≤ C * U.card)
    (hR : 0 < R) (ht : 0 < τ) (he : 0 < ε) (he' : 16 * C^2 * R^6 * ε ≤ τ^2)
    (ha : ∀ i ∈ I, ∑ x ∈ U, a i x = 0) (hb : ∀ i ∈ I, ∑ x ∈ U, b i x = 0)
    (hn : ∀ i ∈ I, ∑ x ∈ U, ‖b i x‖ ^ 2 = U.card)
    (ha' : ∀ i ∈ I, ∀ x ∈ U, ‖a i x‖ ≤ R) (hb' : ∀ i ∈ I, ∀ x ∈ U, ‖b i x‖ ≤ R)
    (hm : mass U I (noise I a) ≤ ε * I.card * (U.card : ℝ)^2)
    (hw : ∀ i ∈ I, ∃ w : Λ → ℂ, (∀ r ∈ D, ‖w r‖ ≤ 4 * R ^ 2) ∧
      ∀ x ∈ U, ∀ y ∈ U, prodGap (a i) (b i) x y = w (d x y)) :
    scatter U a I * U.card ≤ 2 * τ * I.card * (U.card : ℝ)^2 + budget R τ * mixed U I a b := by
  have h := label_test hd pin hc hR ht he he'
    (fun x hx => center_norm hR.le fun i hi => hb' i hi x hx) hm hw
  unfold budget
  linarith only [h, sum_project ht hR ha hb hn ha' hb']

def first (X : ι → Vec) (x : ι) := (X x).1
def second (X : ι → Vec) (x : ι) := (X x).2

theorem mixed_flip (U : Finset ι) (I : Finset J) (a b : J → ι → ℂ) :
    mixed U I b a = mixed U I a b := by
  unfold mixed interaction tensor
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [add_comm]

theorem scatter_cost {I : Finset (ι → Vec)} {t : ℝ}
    (h : Spread U t I) (hu : U.Nonempty) (hi : 2 ≤ I.card) (ht : 0 < t) :
    t * I.card * (U.card : ℝ)^2 ≤
      8 * (scatter U first I * U.card + scatter U second I * U.card) := by
  let Z := fun x => (center I first x, center I second x)
  have c := h.cost ht hi Z
  have he : ∑ X ∈ I, Core.gap U X Z = (scatter U first I + scatter U second I) / U.card := by
    unfold Core.gap scatter
    rw [← sum_div, sum_comm, ← sum_add_distrib]
    simp only [sum_add_distrib]
    rfl
  rw [he, ← mul_div_assoc] at c
  have hp : (0 : ℝ) < U.card := Nat.cast_pos.mpr (card_pos.mpr hu)
  linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp c) hp.le]


theorem no_spread {I : Finset (ι → Vec)}
    (hu : U.Nonempty) (hi : 2 ≤ I.card)
    (hd : ∀ x ∈ U, ∀ y ∈ U, d x y ∈ D) (pin : ∀ x ∈ U, Set.InjOn (d x) U)
    (hc : (D.card : ℝ) ≤ C * U.card)
    (hR : 0 < R) (ht : 0 < τ) (he : 0 < ε) (he' : 16 * C^2 * R^6 * ε ≤ τ^2)
    (hn : ∀ X ∈ I, Core.Normalized U R X)
    (hw : ∀ X ∈ I, ∃ w : Λ → ℂ, (∀ r ∈ D, ‖w r‖ ≤ 4 * R ^ 2) ∧
      ∀ x ∈ U, ∀ y ∈ U, Rigidity.distSq (X x) (X y) = w (d x y))
    (ha : mass U I (noise I first) ≤ ε * I.card * (U.card : ℝ)^2)
    (hb : mass U I (noise I second) ≤ ε * I.card * (U.card : ℝ)^2)
    (hm : mixed U I first second ≤ τ / budget R τ * I.card * (U.card : ℝ)^2) :
    ¬ Spread U (64 * τ) I := by
  have fa := fun X hX => (hn X hX).1
  have fb := fun X hX => (hn X hX).2.1
  have na := fun X hX => (hn X hX).2.2.1
  have nb := fun X hX => (hn X hX).2.2.2.1
  have ba := fun X hX x hx => ((hn X hX).2.2.2.2 x hx).1
  have bb := fun X hX x hx => ((hn X hX).2.2.2.2 x hx).2
  have ca := coordinate_bound (a := first) (b := second) hd pin hc hR ht he he'
    fa fb nb ba bb ha hw
  have cb := coordinate_bound (a := second) (b := first) hd pin hc hR ht he he'
    fb fa na bb ba hb (by
      intro X hx
      obtain ⟨w,hw',e⟩ := hw X hx
      refine ⟨w,hw',fun x hx y hy => ?_⟩
      rw [← e x hx y hy,prodGap,mul_comm]
      rfl)
  rw [mixed_flip] at cb
  have hp : 0 < budget R τ := by unfold budget; positivity
  have cm := mul_le_mul_of_nonneg_left hm hp.le
  rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hp.ne'] at cm
  have hi' : (0 : ℝ) < I.card := Nat.cast_pos.mpr (by omega)
  have hu' : (0 : ℝ) < U.card := Nat.cast_pos.mpr (card_pos.mpr hu)
  intro h
  linarith only [ca,cb,cm,scatter_cost h hu hi (by positivity),
    show (0:ℝ) < τ * I.card * (U.card : ℝ)^2 by positivity]

end
end Erdos657.Packing
