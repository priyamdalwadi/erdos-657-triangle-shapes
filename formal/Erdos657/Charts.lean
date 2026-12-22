import Erdos657.ChartsSelection
import Erdos657.ChartsLines

/-!
# The regular chart construction

The two geometric inputs concern a single embedding. They ask respectively
for simultaneous scales with two spread marginals, and for exclusion of
an affine graph on a bounded set with those marginals. Neither uses packing
or quantifies over a common list of charts for different embeddings.
-/

namespace Erdos657.Charts
open Derivative Finset Rigidity
open scoped Classical

/-- A finite formulation of the tightness and nonconstant-marginal input.
The witness H can depend freely on the embedding. The parameter d allows
the fraction of points needed for spread to depend on the embedding too. -/
def MarginalScales : Prop :=
  ∀ C : ℕ, ∃ A n₀ : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ P : Finset Core.Point,
    n₀ ≤ P.card → Reduction.Proper P → (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card → ∀ o e : G, e ≠ o →
    let Q := Core.array o e
    ∀ f : Core.Image Q, ∃ (d : Fin A) (s t : Vec) (H : Finset G),
      s.1 * s.2 ≠ 0 ∧ 2 * Hᶜ.card < G.card / budget C (d.val+1) ∧
      InBox H (Core.row Q f s t) B ∧
      ∀ W ⊆ H, 2 * (d.val+1) * Wᶜ.card ≤ G.card → Axes W (Core.row Q f s t) B

/-- Finite complex-line exclusion. Only one witness outside each tube
about a graph of the first coordinate is needed. -/
def GraphExclusion : Prop :=
  ∀ C : ℕ, ∀ B : ℝ, 0 < B → ∃ n₀ : ℕ, ∃ L : ℝ, 0 < L ∧ ∀ P : Finset Core.Point,
    n₀ ≤ P.card → Reduction.Proper P → (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card → ∀ o e : G, e ≠ o →
    let Q := Core.array o e
    ∀ (f : Core.Image Q) (s t : Vec), s.1 * s.2 ≠ 0 →
    let X := Core.row Q f s t
    ∀ W : Finset G, G.card ≤ 2 * W.card → InBox W X B → Axes W X B →
      ∀ a b : ℂ, ∃ i ∈ W, 1 ≤ L * ‖(X i).2 - a * (X i).1 - b‖ ^ 2

section Counts

variable {C n d A : ℕ} {G P : Finset Core.Point} {J H U : Finset G}

private theorem penalty_le_budget (C : ℕ) (hd : 0 < d) : penalty C d ≤ budget C d := by
  have hp : 0 < penalty C d := by unfold penalty; positivity
  exact (Nat.le_mul_of_pos_right _ hp).trans (Nat.le_mul_of_pos_right _ (by positivity))

private theorem size_chart (hd : 0 < d) (hg : G ⊆ P) (hn : 0 < G.card)
    (hp : 1024 * (C+1) ≤ P.card) (hs : penalty C d * Uᶜ.card ≤ G.card) :
    8 * Uᶜ.card < Fintype.card G ∧ 2 * Uᶜ.card < Selection.cutoff C P.card := by
  have hx : 1024 * (C+1) ≤ penalty C d := Nat.le_mul_of_pos_right _ hd
  have hh := (Nat.mul_le_mul_right Uᶜ.card hx).trans hs
  have hl := (Nat.mul_le_mul_right Uᶜ.card (by omega : 1024 ≤ 1024 * (C+1))).trans hh
  rw [Fintype.card_coe]
  refine ⟨by omega,?_⟩
  have hw : 4 * ((2 * Uᶜ.card) * (128 * (C+1))) ≤ G.card := by
    calc
      _ = 1024 * (C+1) * Uᶜ.card := by ring
      _ ≤ _ := hh
  have := card_le_card hg
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 128 * (C+1))).mpr
  rw [Nat.succ_mul]
  omega

private theorem size_row (hd : 0 < d)
    (hj : penalty C d * Jᶜ.card ≤ 2 * G.card)
    (hh : 2 * Hᶜ.card < G.card / budget C d) :
    2 * (2*d) * (J ∩ H)ᶜ.card ≤ G.card := by
  have hp : 16*d ≤ penalty C d := Nat.mul_le_mul_right _ (by omega : 16 ≤ 1024 * (C+1))
  have hj' := (Nat.mul_le_mul_right Jᶜ.card hp).trans hj
  have ht : Hᶜ.card ≤ G.card / budget C d := by omega
  have hh' := (Nat.mul_le_mul_right Hᶜ.card (hp.trans (penalty_le_budget _ hd))).trans
    ((Nat.mul_le_mul_left _ ht).trans (Nat.mul_div_le _ _))
  have h : (J ∩ H)ᶜ.card ≤ Jᶜ.card + Hᶜ.card := by
    rw [compl_inter]
    exact card_union_le _ _
  rw [mul_assoc] at hj' hh'
  have hm := Nat.mul_le_mul_left d h
  rw [mul_add] at hm
  rw [mul_assoc,mul_assoc]
  omega

private theorem large_row (hd : 0 < d) (hw : 2*d*Jᶜ.card ≤ G.card) :
    G.card ≤ 2 * J.card := by
  have := (Nat.mul_le_mul_right Jᶜ.card (by omega : 2 ≤ 2*d)).trans hw
  rw [card_compl,Fintype.card_coe] at this
  omega

private theorem enough_edges {r : ℕ} (hd : 0 < d) (ha : d ≤ A)
    (hl : budget C A ≤ G.card) (hr : G.card / budget C d ≤ r) :
    ((2 : ℝ) * budget C A)⁻¹ * U.card ≤ r := by
  have hD := budget_pos C (hd.trans_le ha)
  have ht : G.card / budget C A ≤ G.card / budget C d :=
    Nat.div_le_div_left (budget_mono C ha) (budget_pos C hd)
  have hu : U.card ≤ G.card := by simpa using card_le_univ U
  have hq : 1 ≤ G.card / budget C A := (Nat.le_div_iff_mul_le hD).mpr (by simpa)
  have h₁ := Nat.mod_lt G.card hD
  have h₂ := Nat.mod_add_div G.card (budget C A)
  have h₃ := Nat.le_mul_of_pos_right (budget C A) hq
  have h₄ := Nat.mul_le_mul_left (budget C A) (ht.trans hr)
  have hh : U.card ≤ 2 * budget C A * r := by rw [mul_assoc]; omega
  rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 2 * budget C A)]
  exact_mod_cast hh

end Counts

section Construction

variable {ι : Type*} {Q : ι → Core.Point} {U : Finset ι} {s t : Vec}
  {f : Core.Image Q} {L M α : ℝ}

private theorem finish (hL : 0 < L) (hM : 0 < M) (hne : U.Nonempty)
    (hs : s.1 * s.2 ≠ 0)
    (h : ∀ i ∈ U, ∃ J ⊆ U, U.card ≤ 2 * J.card ∧
      (∀ j ∈ J, α * U.card ≤ ((fiber U (label Q) (label Q i j)).card : ℝ)) ∧
      Moment J (Core.row Q f s t) L ∧ energy (Core.row Q f s t i) ≤ M) :
    ∃ a b : Vec, a.1 * a.2 ≠ 0 ∧
      Core.Normalized U (Real.sqrt (2*L) * (Real.sqrt M + Real.sqrt M)) (Core.row Q f a b) ∧
      Regular U Q (Core.row Q f a b) α (2 * (M * L))⁻¹ := by
  have he (i) (hi : i ∈ U) : energy (Core.row Q f s t i) ≤ M := by
    obtain ⟨_,_,_,_,_,hi'⟩ := h i hi
    exact hi'
  have hm : Moment U (Core.row Q f s t) (2 * L) := by
    obtain ⟨i,hi⟩ := hne
    obtain ⟨J,hJ,hc,_,hj,_⟩ := h i hi
    exact hj.extend hL.le hJ hc
  obtain ⟨a,b,ha,h₁,h₂,hn⟩ := scale_pair hM (by positivity) hne he hm
  have heq : Core.row Q f (a*s) (a*t+b) = fun i => a * Core.row Q f s t i + b := by
    funext i
    ext1
    all_goals simp only [Core.row,Function.comp_apply,Rigidity.normalize,Prod.fst_add,Prod.snd_add,
      Prod.fst_mul,Prod.snd_mul,mul_add,mul_assoc,add_assoc]
  refine ⟨a*s,a*t+b,?_,?_,?_⟩
  · change a.1 * s.1 * (a.2 * s.2) ≠ 0
    rw [mul_mul_mul_comm]
    exact mul_ne_zero ha hs
  · rwa [heq]
  rw [heq]
  intro i hi
  obtain ⟨J,hJ,hc,hr,hj,_⟩ := h i hi
  refine ⟨J,hJ,hc,hr,?_⟩
  intro v
  have hlow := scale_moment hM hj (a := a) (b := b) h₁ h₂ v
    (mean J fun k => polar (a * Core.row Q f s t k + b) v)
  rw [show 2 * (2 * (M * L))⁻¹ = (M * L)⁻¹ by field_simp, mul_assoc,
    inv_mul_le_iff₀ (by positivity : 0 < M * L)]
  exact hlow

end Construction

private theorem fiber_eq {ι Λ : Type*} {d : ι → ι → Λ} {r : Λ}
    {p : ι × ι} {U : Finset ι} (hp : p ∈ fiber U d r) : r = d p.1 p.2 :=
  (mem_filter.mp hp).2.symm

/-- The chart list is chosen independently of the embeddings. A separate
bounded set and a separate affine map for each embedding suffice for both
the selection of the chart and the uniform control on all its rows. -/
theorem regular_of_scales_graph (scales : MarginalScales) (graph : GraphExclusion) :
    RegularCharts := by
  intro C
  obtain ⟨A,n₁,B,hB,H₁⟩ := scales C
  obtain ⟨n₂,L,hL,H₂⟩ := graph C B hB
  let D := budget C (A+1)
  let T := factor B (2 * (2 * (A+1 : ℕ) : ℝ) * L)
  let M := T * (5 * B ^ 2) ^ 2
  have hD : 0 < D := budget_pos C (Nat.succ_pos A)
  have hT : 0 < T := by unfold T factor; positivity
  have hM : 0 < M := by unfold M; positivity
  refine ⟨A,n₁+n₂+2*D+1024*(C+1),Real.sqrt (2*T) * (Real.sqrt M + Real.sqrt M),
    ((2 : ℝ) * D)⁻¹,(2*(M*T))⁻¹,by positivity,by positivity,?_⟩
  intro P hn hp hd G hG hl _ o e he Q
  have hnG : 0 < G.card := by omega
  have hbig : D ≤ G.card := by omega
  have hlarge : 1024 * (C+1) ≤ P.card := (Nat.le_add_left _ _).trans hn
  have hrow := fun d : Fin A => pattern_rows (d := d.val+1) hnG hp hd hG hl he
  choose U hU hr using hrow
  have hsize (d : Fin A) := size_chart (Nat.succ_pos d.val) hG hnG hlarge (hU d)
  have hproper : Rigidity.Proper (Core.split Q) :=
    fun i x y h => Subtype.ext (Core.pin_inj hp (hG i.2) (hG x.2) (hG y.2)
      ((Core.split_eq he i x i y).mp h))
  choose k s t H hnz hout hb hax using H₁ P (by omega) hp hd G hG hl o e he
  have good (f : Core.Image Q) : ∃ a b : Vec, a.1 * a.2 ≠ 0 ∧
      Core.Normalized (U (k f)) (Real.sqrt (2*T) * (Real.sqrt M + Real.sqrt M))
        (Core.row Q f a b) ∧
      Regular (U (k f)) Q (Core.row Q f a b) ((2 : ℝ) * D)⁻¹ (2*(M*T))⁻¹ := by
    let d := (k f).val+1
    let X := Core.row Q f (s f) (t f)
    have hd' : 0 < d := Nat.succ_pos _
    have hda : d ≤ A+1 := (Nat.succ_le_of_lt (k f).isLt).trans (Nat.le_succ A)
    have hu : (U (k f)).Nonempty := by
      have h := (hsize (k f)).1
      rw [card_compl] at h
      apply card_pos.mp
      omega
    apply finish hT hM hu (hnz f)
    intro i hi
    obtain ⟨Z,hz,hz',hzr⟩ := hr (k f) i hi
    let J := Z ∩ H f
    have hj : J ⊆ Z := inter_subset_left
    have hj' : J ⊆ H f := inter_subset_right
    have hbound : 2 * (2*d) * Jᶜ.card ≤ G.card := size_row hd' hz' (hout f)
    have hsmall : 2*d*Jᶜ.card ≤ G.card := by rw [mul_assoc] at hbound; omega
    have hjc := large_row hd' hsmall
    have hnJ : J.Nonempty := card_pos.mp (by omega)
    have hbox : InBox J X B := fun j h => hb f j (hj' h)
    have haxes : Axes J X B := hax f J hj' hsmall
    have hgraph (a b : ℂ) : (J.card : ℝ) ≤
        2 * (2 * (A+1 : ℕ) : ℝ) * L * ∑ j ∈ J, ‖(X j).2 - a * (X j).1 - b‖ ^ 2 := by
      let g := fun j => L * ‖(X j).2 - a * (X j).1 - b‖ ^ 2
      have hw (W : Finset G) (hw : W ⊆ J) (hw' : 2*d*Wᶜ.card ≤ Fintype.card G) :
          ∃ i ∈ W, 1 ≤ g i := by
        rw [Fintype.card_coe] at hw'
        exact H₂ P (by omega) hp hd G hG hl o e he f (s f) (t f) (hnz f) W
          (large_row hd' hw') (fun j h => hbox j (hw h)) (hax f W (hw.trans hj') hw') a b
      have r := average_of_outside (Nat.mul_le_mul_left 2 hda)
        (by simpa only [Fintype.card_coe] using hbound) g (fun _ => by unfold g; positivity) hw
      unfold g at r
      rw [← mul_sum,← mul_assoc,Nat.cast_mul,Nat.cast_ofNat] at r
      exact r
    have hm : Moment J X T := moment_of_graph hB.le (by positivity) hbox haxes hgraph
    have hcard : (U (k f)).card ≤ G.card := by simpa using card_le_univ (U (k f))
    refine ⟨J,hj.trans hz,hcard.trans hjc,
      fun j h => enough_edges hd' hda hbig (hzr j (hj h)),hm,?_⟩
    apply bound_pin hB.le hT.le (hb f) hj' hnJ hm
    intro j h
    have rich : Rich (Core.split Q) (H f) i j :=
      ⟨fiber (U (k f)) (label Q) (label Q i j), (hout f).trans_le (hzr j (hj h)),
        fun _ hp' => fiber_eq hp'⟩
    obtain ⟨a,ha,b,hb',he'⟩ := rich.represented hproper
    refine ⟨a,ha,b,hb',?_⟩
    simp only [Core.row,Function.comp_apply,distSq_normalize]
    exact congrArg (fun z => (s f).1 * (s f).2 * f z) he'
  choose a b ha hnorm hreg using good
  exact ⟨U,k,a,b,hsize,ha,hnorm,hreg⟩

end Erdos657.Charts
