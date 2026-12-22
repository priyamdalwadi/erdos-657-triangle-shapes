import Erdos657.ChartsBoxes
import Erdos657.LocalSitesScales
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A common bounded part from pinned logarithmic bins

We extract a dense graph of comparable pairs in both coordinates. Counting
two-edge paths places a dense family of these edges in a common bounded
box about one vertex. For each scalar center, one endpoint of each edge
is outside its unit disk.
-/

namespace Erdos657.Charts
open Finset Real Lower.LocalSites
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem has_many (E : Finset (ι × ι)) (hn : 0 < Fintype.card ι) :
    ∃ u : ι, E.card ^ 2 ≤ Fintype.card ι ^ 2 * (E.filter fun p => (p.1,u) ∈ E).card := by
  let d := fun i => (univ.filter fun j => (i,j) ∈ E).card
  let w := fun u => (E.filter fun p => (p.1,u) ∈ E).card
  have hsum (f : ι → ℕ) : (∑ p ∈ E, f p.1) = ∑ i, d i * f i := by
    have hs : E = ((univ ×ˢ univ).filter fun p => p ∈ E) := by ext; simp
    conv_lhs => rw [hs,sum_filter,sum_product]
    refine sum_congr rfl fun i _ => ?_
    simp only [← sum_filter,sum_const,smul_eq_mul,d]
  have hcount : E.card = ∑ i, d i := by simpa using hsum (fun _ => 1)
  have hsq : (∑ u, w u) = ∑ i, d i ^ 2 := by
    have he (u : ι) : w u = ∑ p ∈ E, if (p.1,u) ∈ E then 1 else 0 := by simp [w]
    simp_rw [he]
    rw [sum_comm]
    simp only [sum_boole,Nat.cast_id,sq]
    exact hsum d
  obtain ⟨u,_,hu⟩ := exists_max_image univ w (card_pos.mp (by simpa))
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun _ => (1:ℕ)) d
  simp only [one_mul,one_pow,sum_const,card_univ,smul_eq_mul,mul_one] at hcs
  rw [← hcount,← hsq] at hcs
  refine ⟨u,hcs.trans ?_⟩
  have h := sum_le_sum hu
  rw [sum_const,card_univ,smul_eq_mul] at h
  rw [sq,mul_assoc]
  exact Nat.mul_le_mul_left _ h

private theorem reference_of_edges {x y : ι → ℂ} {k : ℕ} {E : Finset (ι × ι)}
    (hn : 0 < Fintype.card ι) (hc : Fintype.card ι ^ 2 ≤ E.card * k)
    (hb : ∀ p ∈ E, ‖x p.1‖ ≤ 12 ∧ ‖y p.1‖ ≤ 12 ∧ ‖x p.2‖ ≤ 12 ∧ ‖y p.2‖ ≤ 12)
    (hs : ∀ p ∈ E, 2 ≤ ‖x p.1 - x p.2‖) :
    JointReference x y (2*k+12) := by
  intro c
  let S := univ.filter fun i => ‖x i‖ ≤ 12 ∧ ‖y i‖ ≤ 12 ∧ 1 ≤ ‖x i - c‖
  have hcover : E ⊆ (S ×ˢ univ) ∪ (univ ×ˢ S) := by
    intro p hp
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hb p hp
    by_cases h : 1 ≤ ‖x p.1 - c‖
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,h₁,h₂,h⟩,mem_univ _⟩)
    have h' : 1 ≤ ‖x p.2 - c‖ := by
      have ht := norm_sub_le_norm_sub_add_norm_sub (x p.1) c (x p.2)
      rw [norm_sub_rev c] at ht
      linarith only [ht,hs p hp,h]
    exact mem_union_right _ (mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,h₃,h₄,h'⟩⟩)
  refine ⟨S,?_,?_⟩
  · have h := (card_le_card hcover).trans (card_union_le _ _)
    rw [card_product,card_product,card_univ] at h
    apply Nat.le_of_mul_le_mul_left _ hn
    rw [← sq]
    exact (hc.trans (Nat.mul_le_mul_right _ h)).trans (by simp only [add_mul,mul_add]; nlinarith)
  intro i hi
  obtain ⟨_,h₁,h₂,h₃⟩ := mem_filter.mp hi
  have ht : (12 : ℝ) ≤ (↑(2*k+12) : ℝ) := by exact_mod_cast (Nat.le_add_left 12 (2*k))
  exact ⟨h₁.trans ht,h₂.trans ht,h₃⟩

def mark (x : ι → ℂ) (i j : ι) := ⌊log ‖x j - x i‖⌋

def unit (z : ℤ) : ℂ := (2 / exp z : ℝ)

theorem unit_ne (z : ℤ) : unit z ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)

omit [Fintype ι] [DecidableEq ι] in
private theorem band_gap {x : ι → ℂ} (hx : Function.Injective x) {i j : ι}
    (hij : i ≠ j) {z : ℤ} (hz : mark x i j = z) :
    2 ≤ ‖unit z * (x i - x j)‖ ∧ ‖unit z * (x i - x j)‖ ≤ 6 := by
  subst z
  let t := ‖x j - x i‖
  have ht : 0 < t := norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne hij.symm))
  have hl := exp_le_exp.mpr (Int.floor_le (log t))
  have hu := exp_lt_exp.mpr (Int.lt_floor_add_one (log t))
  rw [exp_log ht] at hl
  rw [exp_log ht,exp_add] at hu
  rw [unit,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),norm_sub_rev,
    div_mul_eq_mul_div,le_div_iff₀ (exp_pos _),div_le_iff₀ (exp_pos _)]
  change 2 * exp (⌊log t⌋ : ℤ) ≤ 2 * t ∧ 2 * t ≤ 6 * exp (⌊log t⌋ : ℤ)
  constructor
  · linarith only [hl]
  · linarith only [hu,mul_lt_mul_of_pos_left exp_one_lt_three (exp_pos (⌊log t⌋ : ℤ))]

private theorem common_part {E : Finset (ι × ι)} {x y : ι → ℂ} {k : ℕ}
    (hn : 0 < Fintype.card ι) (hc : Fintype.card ι ^ 2 ≤ E.card * k)
    (he : ∀ p ∈ E, 2 ≤ ‖x p.1 - x p.2‖ ∧ ‖x p.1 - x p.2‖ ≤ 6 ∧
      2 ≤ ‖y p.1 - y p.2‖ ∧ ‖y p.1 - y p.2‖ ≤ 6) :
    ∃ u, JointReference (fun i => x i - x u) (fun i => y i - y u) (2*k^2+12) ∧
      JointReference (fun i => y i - y u) (fun i => x i - x u) (2*k^2+12) := by
  obtain ⟨u,hu⟩ := has_many E hn
  let A := E.filter fun p => (p.1,u) ∈ E
  have hsize : Fintype.card ι ^ 2 ≤ A.card * k^2 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < Fintype.card ι ^ 2)
    calc
      _ ≤ (E.card*k)^2 := by rw [← sq]; exact Nat.pow_le_pow_left hc _
      _ ≤ _ := by rw [mul_pow,← mul_assoc]; exact Nat.mul_le_mul_right _ hu
  have hb (p) (hp : p ∈ A) : ‖x p.1 - x u‖ ≤ 12 ∧ ‖y p.1 - y u‖ ≤ 12 ∧
      ‖x p.2 - x u‖ ≤ 12 ∧ ‖y p.2 - y u‖ ≤ 12 := by
    obtain ⟨hp',hr⟩ := mem_filter.mp hp
    obtain ⟨_,h₁,_,h₂⟩ := he p hp'
    obtain ⟨_,h₃,_,h₄⟩ := he (p.1,u) hr
    dsimp only at h₃ h₄
    rw [norm_sub_rev] at h₁ h₂
    exact ⟨by linarith,by linarith,
      by linarith [norm_sub_le_norm_sub_add_norm_sub (x p.2) (x p.1) (x u)],
      by linarith [norm_sub_le_norm_sub_add_norm_sub (y p.2) (y p.1) (y u)]⟩
  refine ⟨u,reference_of_edges hn hsize hb ?_,reference_of_edges hn hsize ?_ ?_⟩
  · intro p hp
    rw [sub_sub_sub_cancel_right]
    exact (he _ (mem_filter.mp hp).1).1
  · intro p hp
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hb p hp
    exact ⟨h₂,h₁,h₄,h₃⟩
  · intro p hp
    rw [sub_sub_sub_cancel_right]
    exact (he _ (mem_filter.mp hp).1).2.2.1

def PinnedBins (x : ι → ℂ) (h j : ℕ) :=
  ∀ u : ι, Clumped univ (fun i => mark x i u) h j

def gain (F : ℕ → ℕ) (h : ℕ) := 3 * F (32*h^2) * (8*h^2)

private theorem edges_bin {F : ℕ → ℕ} (x : ι → ℂ) (hx : Function.Injective x)
    (hn : 2 ≤ Fintype.card ι) (h : ℕ) (hp : PinnedBins x (32*h^2) (F (32*h^2))) :
    Clumped (univ : Finset ι).offDiag (fun p => mark x p.1 p.2) h (gain F h) :=
  from_pins (mark x) (scale_complex hx).compare (by simpa) (fun u _ => hp u)

private theorem first_box {F : ℕ → ℕ} {x y : ι → ℂ}
    (hx : Function.Injective x) (hy : Function.Injective y) (hn : 2 ≤ Fintype.card ι)
    (hp : PinnedBins x (32*2^2) (F (32*2^2)))
    (hq : PinnedBins y (32*(gain F 2+1)^2) (F (32*(gain F 2+1)^2))) :
    let k := 2*(2*gain F (gain F 2+1))^2+12
    ∃ (u : ι) (a b : ℂ), a ≠ 0 ∧ b ≠ 0 ∧
      JointReference (fun i => a*x i - a*x u) (fun i => b*y i - b*y u) k ∧
      JointReference (fun i => b*y i - b*y u) (fun i => a*x i - a*x u) k := by
  intro k
  let U := (univ : Finset ι).offDiag
  have hsize : Fintype.card ι ^ 2 ≤ 2 * U.card := by
    unfold U
    rw [offDiag_card,card_univ]
    nlinarith [Nat.sub_add_cancel (show Fintype.card ι ≤ Fintype.card ι * Fintype.card ι by
      nlinarith)]
  have hu : 0 < U.card := by nlinarith
  obtain ⟨z,hz⟩ := edges_bin (F := F) x hx hn 2 hp U Subset.rfl
    (show U.card < U.card * 2 by omega)
  let E := U.filter fun p => mark x p.1 p.2 = z
  have hE : U.card < E.card * (gain F 2+1) := by
    change U.card ≤ E.card * gain F 2 at hz
    have h₀ : 0 < E.card := Nat.pos_of_mul_pos_right (hu.trans_le hz)
    rw [mul_add,mul_one]
    omega
  obtain ⟨w,hw⟩ := edges_bin (F := F) y hy hn (gain F 2+1) hq E (filter_subset _ _) hE
  let D := E.filter fun p => mark y p.1 p.2 = w
  have hD : Fintype.card ι ^ 2 ≤ D.card * (2 * gain F (gain F 2+1)) :=
    hsize.trans ((Nat.mul_le_mul_left 2 hw).trans_eq (mul_left_comm _ _ _))
  have hgap (p) (h : p ∈ D) :
      2 ≤ ‖unit z * x p.1 - unit z * x p.2‖ ∧ ‖unit z * x p.1 - unit z * x p.2‖ ≤ 6 ∧
      2 ≤ ‖unit w * y p.1 - unit w * y p.2‖ ∧ ‖unit w * y p.1 - unit w * y p.2‖ ≤ 6 := by
    obtain ⟨he,h₂⟩ := mem_filter.mp h
    obtain ⟨hu,h₁⟩ := mem_filter.mp he
    have hne := (mem_offDiag.mp hu).2.2
    rw [← mul_sub,← mul_sub]
    exact ⟨(band_gap hx hne h₁).1,(band_gap hx hne h₁).2,band_gap hy hne h₂⟩
  obtain ⟨u,ha,hb⟩ := common_part (x := fun i => unit z * x i) (y := fun i => unit w * y i)
    (by omega) hD hgap
  exact ⟨u,unit z,unit w,unit_ne z,unit_ne w,ha,hb⟩

private theorem scale_slice {x : ι → ℂ} {d J : ℕ} (hx : Function.Injective x)
    (hn : 2*d < Fintype.card ι) (hp : PinnedBins x (2*d) J)
    (u : ι) (a : ℂ) (S : Finset ι) (hs : Fintype.card ι ≤ d*S.card) :
    ∃ E ⊆ S, Fintype.card ι ≤ J*E.card ∧
      Fits (rad (fun i => a*x i - a*x u)) 4 E := by
  have hS : (univ : Finset ι).card < (S.erase u).card * (2*d) := by
    have h₁ := Nat.mul_le_mul_left d (show S.card ≤ (S.erase u).card + 1 by
      by_cases h : u ∈ S
      · exact (card_erase_add_one h).symm.le
      · rw [erase_eq_of_notMem h]; omega)
    rw [mul_add,mul_one] at h₁
    rw [card_univ,mul_left_comm,mul_comm _ d]
    omega
  obtain ⟨z,hz⟩ := hp u (S.erase u) (subset_univ _) hS
  let T := (S.erase u).filter fun i => mark x i u = z
  rw [card_univ,mul_comm _ J] at hz
  refine ⟨T,(filter_subset _ _).trans (erase_subset _ _),hz,?_⟩
  have hb (i) (hi : i ∈ T) := band_gap hx (mem_erase.mp (mem_filter.mp hi).1).1
    (mem_filter.mp hi).2
  intro i hi j hj
  have hgap : ‖x i - x u‖ ≤ 4 * ‖x j - x u‖ := by
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (unit_ne z))
    have hi' := (hb i hi).2
    have hj' := (hb j hj).1
    rw [norm_mul] at hi' hj'
    linarith only [hi',hj']
  dsimp only [rad]
  rw [← mul_sub,← mul_sub,norm_mul,norm_mul]
  apply max_le
  · linarith only [le_max_left (1 : ℝ) (‖a‖ * ‖x j - x u‖)]
  · linarith only [le_max_right (1 : ℝ) (‖a‖ * ‖x j - x u‖),
      mul_le_mul_of_nonneg_left hgap (norm_nonneg a)]

def SplitPins : Prop :=
  ∀ C : ℕ, ∃ F : ℕ → ℕ, ∀ R : ℕ, ∃ n₀ : ℕ,
    ∀ P : Finset Core.Point, n₀ ≤ P.card → Reduction.Proper P →
    (Shapes.distances P).card ≤ C * P.card → ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card →
    ∀ o e : G, e ≠ o →
    let Q := Core.array o e
    ∀ f : Core.Image Q, ∀ h : ℕ, 0 < h → h ≤ R →
      PinnedBins (fun i => f (Core.split Q i).1) h (F h) ∧
      PinnedBins (fun i => f (Core.split Q i).2) h (F h)

theorem annuli_of_pins (pins : SplitPins) : Annuli := by
  intro C
  obtain ⟨F,hpins⟩ := pins C
  let k := 2*(2*gain F (gain F 2+1))^2+12
  refine ⟨k,by unfold k; omega,fun d => F (2*d),?_⟩
  intro R
  obtain ⟨n₀,hF⟩ := hpins (32*2^2 + 32*(gain F 2 + 1)^2 + 2*R)
  refine ⟨n₀+4*R+4,?_⟩
  intro P hn hp hd G hG hl o e he Q f
  let x := fun i => f (Core.split Q i).1
  let y := fun i => f (Core.split Q i).2
  have hneq (i j : G) (h : x i = x j ∨ y i = y j) : i = j := by
    have hzero : Rigidity.distSq (Core.split Q i) (Core.split Q j) =
        Rigidity.distSq (Core.split Q i) (Core.split Q i) := by
      apply f.injective
      simp only [Rigidity.distSq,map_mul,map_sub]
      unfold x y at h
      rcases h with h | h <;> simp [h]
    have ht := (Core.split_eq he i j i i).mp hzero
    rw [Core.d_self] at ht
    exact Subtype.ext (by_contra fun hh => Core.d_ne hh ht)
  have hx : Function.Injective x := fun i j h => hneq i j (.inl h)
  have hy : Function.Injective y := fun i j h => hneq i j (.inr h)
  have hN : 2 ≤ Fintype.card G := by rw [Fintype.card_coe]; omega
  have ht := hF P (by omega) hp hd G hG hl o e he f
  obtain ⟨u,a,b,ha,hb,hx',hy'⟩ := first_box (F := F) hx hy hN
    (ht _ (by norm_num) (by omega)).1 (ht _ (by positivity) (by omega)).2
  let s := (a,b)
  let t := (-(a*x u),-(b*y u))
  have hxrow : (fun i => (Core.row Q f s t i).1) = fun i => a*x i - a*x u := by
    funext i
    exact (sub_eq_add_neg _ _).symm
  have hyrow : (fun i => (Core.row Q f s t i).2) = fun i => b*y i - b*y u := by
    funext i
    exact (sub_eq_add_neg _ _).symm
  refine ⟨s,t,mul_ne_zero ha hb,?_⟩
  dsimp only
  rw [hxrow,hyrow]
  refine ⟨hx',hy',?_⟩
  intro d hd' hR S hs
  have hnt : 2*d < Fintype.card G := by rw [Fintype.card_coe]; omega
  simpa only [Fintype.card_coe] using
    scale_slice hx hnt (ht (2*d) (by omega) (by omega)).1 u a S (by simpa using hs)

theorem regular_of_pins (pins : SplitPins) (graph : GraphExclusion) :
    Derivative.RegularCharts := regular_of_annuli (annuli_of_pins pins) graph

end
end Erdos657.Charts
