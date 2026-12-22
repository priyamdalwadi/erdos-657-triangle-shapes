import Erdos657.ChartsRanges

/-!
# Individual ranges within a product scale

One substantial group with comparable first radii controls a product
scale. On either extreme side, a shared distance label then forces two
first radii to be comparable. The middle region is already one box.
-/

namespace Erdos657.Charts
open Finset
open scoped Classical
noncomputable section

variable {ι Λ : Type*} {x y : ι → ℂ} {S E : Finset ι} {P L : ℝ} {i j : ι}

private theorem other (hp : 0 ≤ P) (h : rate x y i ≤ P * rate x y j)
    (h' : rad x j ≤ L * rad x i) : rad y i ≤ P * L * rad y j := by
  apply le_of_mul_le_mul_left _ (rad_pos x i)
  exact h.trans (by
    unfold rate
    linarith only [mul_le_mul_of_nonneg_right h' (mul_nonneg hp (rad_pos y j).le)])

private theorem related (hp : 0 ≤ P) (h : Fits (rate x y) P S)
    (he : E ⊆ S) (he' : Fits (rad x) L E) : Fits (rad y) (P*L) E :=
  fun _ hi _ hj => other hp (h _ (he hi) _ (he hj)) (he' _ hj _ hi)

private def high (x y : ι → ℂ) (E : Finset ι) (i : ι) :=
  ∀ j ∈ E, 2 * rad x j ≤ rad x i ∧ 2 * rad y i ≤ rad y j

private theorem low_witness (hp : 1 ≤ P) (h : Fits (rate x y) P S)
    (he : E ⊆ S) (hi : i ∈ S) (hi' : ¬high x y E i) :
    ∃ j ∈ E, rad x i ≤ (2 * P) * rad x j := by
  unfold high at hi'
  push Not at hi'
  obtain ⟨j,hj,hbad⟩ := hi'
  refine ⟨j,hj,?_⟩
  by_cases hx : 2 * rad x j ≤ rad x i
  · have ht := h i hi j (he hj)
    rw [rate_comm x y] at ht
    rw [mul_comm 2 P]
    exact other (by linarith) ht (hbad hx).le
  · exact (le_of_not_ge hx).trans (mul_le_mul_of_nonneg_right (by linarith) (rad_pos x j).le)

private def middle (P L : ℝ) := 2*P * (L * (P * (2 * P)))

private theorem middle_fit (hp : 1 ≤ P) (hl : 1 ≤ L) (h : Fits (rate x y) P S)
    (he : E ⊆ S) (he' : Fits (rad x) L E)
    (hi : i ∈ S) (hi' : ¬high x y E i) (hj : j ∈ S) (hj' : ¬high y x E j) :
    rad x i ≤ middle P L * rad x j := by
  obtain ⟨u,hu,hui⟩ := low_witness hp h he hi hi'
  rw [rate_comm] at h
  obtain ⟨v,hv,hvj⟩ := low_witness hp h he hj hj'
  have hvx := other (by linarith : 0 ≤ P) (h _ (he hv) _ hj) hvj
  have hux := (he' u hu v hv).trans (mul_le_mul_of_nonneg_left hvx (by linarith))
  unfold middle
  rw [mul_assoc (2*P) _ (rad x j),mul_assoc L]
  exact hui.trans (mul_le_mul_of_nonneg_left hux (by linarith))

private theorem far_share {a b : ι} (he : Fits (rad y) L E)
    (hi : high x y E i) (hj : j ∈ E) (ha : high x y E a) (hb : b ∈ E)
    (hsame : ‖x i - x j‖ * ‖y i - y j‖ = ‖x a - x b‖ * ‖y a - y b‖) :
    rad x i ≤ 16*L * rad x a := by
  have hx := (separated_gap (hi j hj).1).1
  have hy := (separated_gap (hi j hj).2).1
  have hu := (separated_gap (ha b hb).1).2
  have hv := (separated_gap (ha b hb).2).2
  rw [norm_sub_rev] at hy hv
  have hlower := mul_le_mul hx hy (rad_pos _ _).le (by positivity)
  have hupper := mul_le_mul hu hv (norm_nonneg _) (mul_nonneg (by norm_num) (rad_pos _ _).le)
  apply le_of_mul_le_mul_right _ (rad_pos y j)
  linarith only [hlower,hupper,hsame,
    mul_le_mul_of_nonneg_left (he b hb j hj) (rad_pos x a).le]

variable [Fintype ι] [DecidableEq ι] [DecidableEq Λ] {q : ι → ι → Λ} {C k : ℕ}

private def side (L : ℝ) := (16*L)*(16*L)

private theorem high_cover (h : Labels x y q C) (hl : 1 ≤ L)
    (he : Fits (rad y) L E) (hc : Fintype.card ι ≤ k * E.card) (S : Finset ι) :
    ∃ T : Finset (Finset ι), T.card ≤ k*C ∧ S.filter (high x y E) ⊆ T.biUnion id ∧
      ∀ t ∈ T, t ⊆ S ∧ Fits (rad x) (side L) t := by
  obtain ⟨T,ht,hh,hb⟩ := range_cover (S := S.filter (high x y E))
    (by linarith : 1 ≤ 16 * L) (fun i => (rad_pos x i).le) h
    (fun _ => E) (fun _ _ => hc)
    (fun i hi j hj a ha b hb hq => far_share he (mem_filter.mp hi).2 hj
      (mem_filter.mp ha).2 hb (h.same i j a b hq))
  exact ⟨T,ht,hh,fun t h₁ => ⟨(hb t h₁).1.trans (filter_subset _ _),(hb t h₁).2⟩⟩

def boxWidth (P L : ℝ) :=
  max (max (side L) (P * side L)) (max (middle P L) (P * middle P L))

theorem divide_cell (h : Labels x y q C) (hp : 1 ≤ P) (hl : 1 ≤ L)
    (hfit : Fits (rate x y) P S) (he : E ⊆ S)
    (hx : Fits (rad x) L E) (hy : Fits (rad y) L E)
    (hc : Fintype.card ι ≤ k * E.card) {K : ℕ} (hK : boxWidth P L ≤ K) :
    ∃ T : Finset (Finset ι), T.card ≤ k*C+k*C+1 ∧
      (∀ t ∈ T, Comparable x K t ∧ Comparable y K t) ∧ S ⊆ T.biUnion id := by
  obtain ⟨A,ha,haa,hax⟩ := high_cover h hl hy hc S
  obtain ⟨B,hb,hbb,hby⟩ := high_cover h.swap hl hx hc S
  let M := S.filter fun i => ¬high x y E i ∧ ¬high y x E i
  have hm : Fits (rad x) (middle P L) M :=
    fun _ hi _ hj => middle_fit hp hl hfit he hx (mem_filter.mp hi).1
      (mem_filter.mp hi).2.1 (mem_filter.mp hj).1 (mem_filter.mp hj).2.2
  have up {z : ι → ℂ} {t : Finset ι} {r : ℝ} (hr : r ≤ K) (hf : Fits (rad z) r t) :
      Comparable z K t := fun i hi j hj =>
    (rad_ge z i).trans ((hf i hi j hj).trans
      (mul_le_mul_of_nonneg_right hr (rad_pos z j).le))
  refine ⟨insert M (A ∪ B),(card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add ha hb)) _),?_,?_⟩
  · intro t ht
    unfold boxWidth at hK
    simp only [max_le_iff] at hK
    rcases mem_insert.mp ht with rfl | h'
    · exact ⟨up hK.2.1 hm,up hK.2.2 (related (by linarith) hfit (filter_subset _ _) hm)⟩
    rcases mem_union.mp h' with h' | h'
    · obtain ⟨hs,ht⟩ := hax _ h'
      exact ⟨up hK.1.1 ht,up hK.1.2 (related (by linarith) hfit hs ht)⟩
    · obtain ⟨hs,ht⟩ := hby _ h'
      rw [rate_comm] at hfit
      exact ⟨up hK.1.2 (related (by linarith) hfit hs ht),up hK.1.1 ht⟩
  · intro i hi
    by_cases hx' : high x y E i
    · obtain ⟨t,ht,hit⟩ := mem_biUnion.mp (haa (mem_filter.mpr ⟨hi,hx'⟩))
      exact mem_biUnion.mpr ⟨t,mem_insert_of_mem (mem_union_left _ ht),hit⟩
    by_cases hy' : high y x E i
    · obtain ⟨t,ht,hit⟩ := mem_biUnion.mp (hbb (mem_filter.mpr ⟨hi,hy'⟩))
      exact mem_biUnion.mpr ⟨t,mem_insert_of_mem (mem_union_right _ ht),hit⟩
    exact mem_biUnion.mpr ⟨M,mem_insert_self _ _,mem_filter.mpr ⟨hi,hx',hy'⟩⟩

section Images

/-- Positive mass on a bounded part away from each scalar center, and
a substantial annulus in the first coordinate of every large subset.
The radii of the annuli are truncated below at one. -/
def Annuli : Prop :=
  ∀ C : ℕ, ∃ k : ℕ, 1 ≤ k ∧ ∃ F : ℕ → ℕ, ∀ R : ℕ, ∃ n₀ : ℕ,
    ∀ P : Finset Core.Point, n₀ ≤ P.card → Reduction.Proper P →
    (Shapes.distances P).card ≤ C * P.card → ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card →
    ∀ o e : G, e ≠ o →
    let Q := Core.array o e
    ∀ f : Core.Image Q, ∃ s t : Derivative.Vec, s.1 * s.2 ≠ 0 ∧
      let x := fun i => (Core.row Q f s t i).1
      let y := fun i => (Core.row Q f s t i).2
      JointReference x y k ∧ JointReference y x k ∧
      ∀ d : ℕ, 1 ≤ d → d ≤ R → ∀ S : Finset G, G.card ≤ d * S.card →
      ∃ E ⊆ S, G.card ≤ F d * E.card ∧ Fits (rad x) 4 E

theorem image_labels {P G : Finset Core.Point} {o e : G} (hp : Reduction.Proper P)
    (hd : (Shapes.distances P).card ≤ C * P.card) (hG : G ⊆ P)
    (hl : 7 * P.card ≤ 8 * G.card) (he : e ≠ o) (f : Core.Image (Core.array o e))
    (s t : Derivative.Vec) :
    let X := Core.row (Core.array o e) f s t
    Labels (fun i => (X i).1) (fun i => (X i).2)
      (fun i j : G => Core.d i j) (2*C+1) := by
  intro X
  constructor
  · exact fun i a b h => Subtype.ext (Core.pin_inj hp (hG i.2) (hG a.2) (hG b.2) h)
  · let q := fun p : G × G => Core.d p.1 p.2
    have hmap : (univ ×ˢ univ).image q ⊆ insert 0 (Shapes.distances P) := by
      intro v hv
      obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hv
      by_cases h : Core.d i j = 0
      · exact mem_insert.mpr (.inl h)
      exact mem_insert.mpr (.inr (mem_erase.mpr
        ⟨h,mem_image.mpr ⟨(i.val,j.val),mem_product.mpr ⟨hG i.2,hG j.2⟩,rfl⟩⟩))
    refine ((card_le_card hmap).trans (card_insert_le _ _)).trans ?_
    have hn := card_pos.mpr (show G.Nonempty from ⟨o,o.2⟩)
    have hcount := Nat.mul_le_mul_left C (by omega : P.card ≤ 2 * G.card)
    rw [Fintype.card_coe,add_mul,one_mul,mul_assoc]
    rw [mul_left_comm] at hcount
    omega
  · intro i j a b h
    have hq : Rigidity.distSq (X i) (X j) = Rigidity.distSq (X a) (X b) := by
      simp only [X,Core.row,Function.comp_apply,Rigidity.distSq_normalize,
        (Core.split_eq he i j a b).mpr h]
    exact (norm_mul _ _).symm.trans ((congrArg norm hq).trans (norm_mul _ _))

theorem boxes_of_annuli (ann : Annuli) : BoxCover := by
  intro C
  obtain ⟨k,hk,F,hann⟩ := ann C
  let D := 2*C+1
  let P₀ := productConst k
  let L₀ := P₀ * 4
  have hp₀ : 1 ≤ P₀ := by
    have h : (1 : ℝ) ≤ 4 * k := by linarith only [show (1 : ℝ) ≤ k by exact_mod_cast hk]
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le h h)
  have hl₀ : 1 ≤ L₀ := by unfold L₀; linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (boxWidth P₀ L₀)
  let K := k + (k*D+1) + m
  let F' := fun d => F d * D + F d * D + 1
  have hkK : k ≤ K := by unfold K; omega
  have hmK : boxWidth P₀ L₀ ≤ K := hm.le.trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  obtain ⟨n₀,hu⟩ := hann (outerLimit C K F')
  refine ⟨K,hk.trans hkK,F',n₀,?_⟩
  intro P hn hp hd G hG hl o e he Q f
  obtain ⟨s,t,hs,hx,hy,hscale⟩ := hu P hn hp hd G hG hl o e he f
  have labels := image_labels hp hd hG hl he f s t
  obtain ⟨T,ht,hc,hfit⟩ := product_cover hk hx hy labels
  refine ⟨s,t,hs,hx.mono hkK,hy.mono hkK,T,ht.trans ?_,hc,?_⟩
  · change k*D+1 ≤ K
    unfold K
    omega
  intro d hd' hd'' S hS hl'
  rw [Fintype.card_coe] at hl'
  obtain ⟨E,hE,hcount,he'⟩ := hscale d hd' hd'' S hl'
  have he₂ := related (zero_le_one.trans hp₀) (hfit S hS) hE he'
  rw [← Fintype.card_coe G] at hcount
  refine divide_cell labels hp₀ hl₀ (hfit S hS) hE ?_ he₂ hcount hmK
  intro i hi j hj
  exact (he' i hi j hj).trans (mul_le_mul_of_nonneg_right
    (by unfold L₀; linarith) (rad_pos _ _).le)

theorem regular_of_annuli (h : Annuli) (g : GraphExclusion) : Derivative.RegularCharts :=
  regular_of_boxes (boxes_of_annuli h) g

end Images
end
end Erdos657.Charts
