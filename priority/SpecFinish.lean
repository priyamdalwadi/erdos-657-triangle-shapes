import SpecGap
import SpecChart

/-!
# The velocity input reduced to bounded-dimensional subspaces

One greedy frame can serve every tolerance on each chart. Its
construction uses the reciprocal of the chart size as its optimization
tolerance. The remaining test only sees the span of the selected modes.
-/

noncomputable section
namespace Erdos657.Velocity.Spec
open Finset Derivative Rigidity Perturb
open scoped Classical

variable {C : ℕ} {P G : Finset Core.Point} {o e : G} {U : Finset G} {R α κ : ℝ}
  {X : G → Vec}

def capacity (C : ℕ) (R κ : ℝ) := ⌈32 * (2 * (C : ℝ) + 1) * R^2 / κ⌉₊

theorem chart_greedy (hp : Reduction.Proper P)
    (hd : (Shapes.distances P).card ≤ C * P.card)
    (sub : G ⊆ P) (hg : 7 * P.card ≤ 8 * G.card) (he : e ≠ o)
    (size : 8 * Uᶜ.card < G.card) (hx : Core.Normalized U R X)
    (reg : Regular U (Core.array o e) X α κ) (hk : 0 < κ) :
    ∃ F : Finset (G → Vec), F.card ≤ capacity C R κ ∧
      Greedy U (label (Core.array o e)) X (Real.sqrt κ) (1 / U.card) F := by
  have pos : 0 < U.card := by
    rw [card_compl,Fintype.card_coe] at size
    omega
  have lim (F : Finset (G → Vec)) (h : Modes U (label (Core.array o e)) X (Real.sqrt κ) F) :
      F.card ≤ capacity C R κ := by
    have a := chart_mode_count hp hd sub hg he size hx reg hk h.1
      (fun i hi => (h.2 i hi).1.1) (fun i hi => (h.2 i hi).1.2)
      (show (Real.sqrt κ)^2 ≤ 2*κ by rw [Real.sq_sqrt hk.le]; linarith)
      (fun i hi => (h.2 i hi).2)
    exact (Nat.cast_le (α := ℝ)).mp (((le_div_iff₀ hk).mpr a).trans (Nat.le_ceil _))
  obtain ⟨F,h⟩ := greedy_exists (card_pos.mp pos) (show 0 < 1 / (U.card : ℝ) by positivity) lim
  exact ⟨F,lim _ h.modes,h⟩

def SpanRigidity : Prop :=
  ∀ C : ℕ, ∀ R α κ : ℝ, 0 < α → 0 < κ → ∃ n₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ P : Finset Core.Point, n₀ ≤ P.card → Reduction.Proper P →
    (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card →
    Selection.RichRows Core.d (Selection.cutoff C P.card) G → ∀ o e : G, e ≠ o →
    ∀ U : Finset G, 8 * Uᶜ.card < G.card → 2 * Uᶜ.card < Selection.cutoff C P.card →
    let Q := Core.array o e
    ∀ (f : Core.Image Q) (s t : Vec),
    let X := Core.row Q f s t
    Core.Normalized U R X → Regular U Q X α κ →
    ∀ F : Finset (G → Vec), F.card ≤ capacity C R κ →
    Greedy U (label Q) X (Real.sqrt κ) (1 / U.card) F →
    SpanGap U (label Q) X F δ

theorem velocity_of_span (h : SpanRigidity) : VelocityRigidity := by
  intro C R α κ ha hk
  obtain ⟨N,δ,hd,test⟩ := h C R α κ ha hk
  let L := (2 : ℝ) ^ capacity C R κ
  let γ := Real.sqrt κ
  let τ := min (γ / (4*L)) (δ / (8*L))
  have hg : 0 < γ := Real.sqrt_pos.mpr hk
  have l : 0 < L := by unfold L; positivity
  have ht : 0 < τ := by unfold τ; positivity
  have a : τ * (4*L) ≤ γ := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have b : τ * (8*L) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨m,hm⟩ := exists_nat_gt (1/τ)
  refine ⟨N+2*m,τ,ht,?_⟩
  intro P hn hp hd' G sub big rich o e he U size cut Q f s t V X hx reg cent orth one
  have hU : m ≤ U.card := by
    rw [card_compl,Fintype.card_coe] at size
    omega
  have q : 1/τ < (U.card : ℝ) := hm.trans_le (Nat.cast_le.mpr hU)
  have pos : 0 < (U.card : ℝ) := (by positivity : 0 < 1/τ).trans q
  have hb : 1/(U.card : ℝ) ≤ τ := (div_le_iff₀ pos).mpr
    (by rw [mul_comm]; exact ((div_lt_iff₀ ht).mp q).le)
  obtain ⟨F,sz,greedy⟩ := chart_greedy hp hd' sub big he size hx reg hk
  have good := test P (by omega) hp hd' G sub big rich o e he U size cut f s t hx reg F sz greedy
  have upper : (2:ℝ)^F.card * (τ + 1 / U.card) ≤ L * (τ + τ) :=
    mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) sz)
      (add_le_add le_rfl hb) (by positivity) l.le
  have more : τ ≤ τ * L := le_mul_of_one_le_right ht.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  exact greedy.gap hg (by positivity) hd good ht.le (by linarith only [upper,a])
    (by linarith only [upper,b,more,ht]) ⟨cent,orth⟩ one

#print axioms chart_greedy
#print axioms velocity_of_span

end Erdos657.Velocity.Spec
