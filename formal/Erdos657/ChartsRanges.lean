import Erdos657.ChartsRadius

/-!
# Covering the occupied ranges by counting distance labels

When each pin contributes many labels and a shared label forces two marks
to be comparable, a maximal disjoint selection of label sets gives a
bounded cover. We first use this on the product of the truncated radii.
-/

namespace Erdos657.Charts
open Finset
open scoped Classical
noncomputable section

variable {ι Λ : Type*}

def Fits (r : ι → ℝ) (L : ℝ) (S : Finset ι) :=
  ∀ i ∈ S, ∀ j ∈ S, r i ≤ L * r j

def rad (x : ι → ℂ) (i : ι) := max 1 ‖x i‖

theorem rad_one (x : ι → ℂ) (i : ι) : 1 ≤ rad x i := le_max_left _ _

theorem rad_pos (x : ι → ℂ) (i : ι) : 0 < rad x i := lt_of_lt_of_le zero_lt_one (rad_one _ _)

theorem rad_ge (x : ι → ℂ) (i : ι) : ‖x i‖ ≤ rad x i := le_max_right _ _

def rate (x y : ι → ℂ) (i : ι) := rad x i * rad y i

theorem rate_pos (x y : ι → ℂ) (i : ι) : 0 < rate x y i := mul_pos (rad_pos _ _) (rad_pos _ _)

theorem rate_comm (x y : ι → ℂ) : rate x y = rate y x := by
  funext i
  exact mul_comm _ _

variable [Fintype ι] [DecidableEq Λ]

structure Labels (x y : ι → ℂ) (q : ι → ι → Λ) (C : ℕ) : Prop where
  inj : ∀ i, Function.Injective (q i)
  small : ((univ ×ˢ univ).image fun p : ι × ι => q p.1 p.2).card ≤ C * Fintype.card ι
  same : ∀ i j a b, q i j = q a b →
    ‖x i - x j‖ * ‖y i - y j‖ = ‖x a - x b‖ * ‖y a - y b‖

variable {x y : ι → ℂ} {q : ι → ι → Λ} {C k : ℕ}

theorem Labels.swap (h : Labels x y q C) : Labels y x q C where
  inj := h.inj
  small := h.small
  same i j a b he := (mul_comm _ _).trans ((h.same i j a b he).trans (mul_comm _ _))

theorem range_cover [DecidableEq ι] {S : Finset ι} {r : ι → ℝ} {L : ℝ}
    (hl : 1 ≤ L) (hr : ∀ i, 0 ≤ r i) (labels : Labels x y q C)
    (p : ι → Finset ι) (hs : ∀ i ∈ S, Fintype.card ι ≤ k * (p i).card)
    (share : ∀ i ∈ S, ∀ j ∈ p i, ∀ a ∈ S, ∀ b ∈ p a, q i j = q a b → r i ≤ L * r a) :
    ∃ T : Finset (Finset ι), T.card ≤ k * C ∧ S ⊆ T.biUnion id ∧
      ∀ t ∈ T, t ⊆ S ∧ Fits r (L * L) t := by
  by_cases hn : S.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hn]
    exact ⟨∅,by simp,empty_subset _,by simp⟩
  have hn' : 0 < Fintype.card ι := (card_pos.mpr hn).trans_le (card_le_univ _)
  let D := fun i => (p i).image (q i)
  let A := S.powerset.filter fun B : Finset ι => Set.PairwiseDisjoint (B : Set ι) D
  have ha : ∅ ∈ A := by simp [A]
  obtain ⟨B,hB,hmax⟩ := exists_max_image A card ⟨_,ha⟩
  obtain ⟨hsub,hdis⟩ := mem_filter.mp hB
  have hb := mem_powerset.mp hsub
  have hc : B.card ≤ k*C := by
    have hbound : B.biUnion D ⊆ (univ ×ˢ univ).image (fun p : ι × ι => q p.1 p.2) := by
      intro d hd
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hd
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨mem_univ _,mem_univ _⟩,rfl⟩
    apply Nat.le_of_mul_le_mul_right _ hn'
    calc
      _ = ∑ _i ∈ B, Fintype.card ι := by simp
      _ ≤ ∑ i ∈ B, k * (D i).card := by
        refine sum_le_sum fun i hi => ?_
        unfold D
        rw [card_image_of_injective _ (labels.inj i)]
        exact hs i (hb hi)
      _ = k * (B.biUnion D).card := by rw [card_biUnion hdis,mul_sum]
      _ ≤ k * (C * Fintype.card ι) := Nat.mul_le_mul_left _ ((card_le_card hbound).trans labels.small)
      _ = _ := (mul_assoc _ _ _).symm
  let cell := fun a => S.filter fun i => r i ≤ L * r a ∧ r a ≤ L * r i
  refine ⟨B.image cell,card_image_le.trans hc,?_,?_⟩
  · intro i hi
    by_cases h : i ∈ B
    · have hi' : r i ≤ L * r i := le_mul_of_one_le_left (hr i) hl
      exact mem_biUnion.mpr ⟨cell i,mem_image_of_mem _ h,mem_filter.mpr ⟨hi,hi',hi'⟩⟩
    have hex : ∃ a ∈ B, ¬Disjoint (D i) (D a) := by
      by_contra! hall
      have hstep : insert i B ∈ A := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi hb),?_⟩
        intro u hu v hv huv
        rcases mem_insert.mp hu with hu' | hu' <;> rcases mem_insert.mp hv with hv' | hv'
        · exact (huv (hu'.trans hv'.symm)).elim
        · rw [hu']
          exact hall _ hv'
        · rw [hv']
          exact (hall _ hu').symm
        · exact hdis hu' hv' huv
      have hle := hmax _ hstep
      rw [card_insert_of_notMem h] at hle
      omega
    obtain ⟨a,ha',hda⟩ := hex
    obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp hda
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    obtain ⟨b,hb',he⟩ := mem_image.mp hz'
    exact mem_biUnion.mpr ⟨cell a,mem_image_of_mem _ ha',mem_filter.mpr
      ⟨hi,share i hi j hj a (hb ha') b hb' he.symm,share a (hb ha') b hb' i hi j hj he⟩⟩
  · intro t ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    refine ⟨filter_subset _ _,?_⟩
    intro i hi j hj
    rw [mul_assoc]
    exact (mem_filter.mp hi).2.1.trans
      (mul_le_mul_of_nonneg_left (mem_filter.mp hj).2.2 (by linarith))

def JointReference (x y : ι → ℂ) (k : ℕ) : Prop :=
  ∀ c : ℂ, ∃ S : Finset ι, Fintype.card ι ≤ k * S.card ∧
    ∀ i ∈ S, ‖x i‖ ≤ k ∧ ‖y i‖ ≤ k ∧ 1 ≤ ‖x i - c‖

theorem JointReference.mono (h : JointReference x y k) {K : ℕ} (hk : k ≤ K) :
    Reference x K := by
  intro c
  obtain ⟨S,hs,hr⟩ := h c
  exact ⟨S,hs.trans (Nat.mul_le_mul_right _ hk),
    fun i hi => ⟨(hr i hi).1.trans (Nat.cast_le.mpr hk),(hr i hi).2.2⟩⟩

omit [Fintype ι] in
theorem separated_gap {i j : ι} (h : 2 * rad x j ≤ rad x i) :
    rad x i ≤ 2 * ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 2 * rad x i := by
  have hi : rad x i = ‖x i‖ :=
    max_eq_right (by
      by_contra! h'
      have : rad x i = 1 := max_eq_left h'.le
      linarith only [h,this,rad_one x j])
  constructor
  · linarith only [h,hi,rad_ge x j,norm_sub_norm_le (x i) (x j)]
  · linarith only [h,hi,rad_ge x j,norm_sub_le (x i) (x j),rad_one x j]

private theorem far_product (hk : (1 : ℝ) ≤ k) (h : JointReference x y k)
    {i : ι} (hi : 2 * (k : ℝ) < rad y i) :
    ∃ S : Finset ι, Fintype.card ι ≤ k * S.card ∧
      ∀ j ∈ S, rate x y i ≤ (4*k : ℝ) * (‖x i - x j‖ * ‖y i - y j‖) ∧
        ‖x i - x j‖ * ‖y i - y j‖ ≤ (4*k : ℝ) * rate x y i := by
  obtain ⟨S,hs,hS⟩ := h (x i)
  refine ⟨S,hs,?_⟩
  intro j hj
  obtain ⟨hx,hy,hs'⟩ := hS j hj
  rw [norm_sub_rev] at hs'
  obtain ⟨h₁,h₂⟩ := separated_gap (x := y) (i := i) (j := j)
    (mul_le_mul_of_nonneg_left (max_le hk hy) (by norm_num) |>.trans hi.le)
  have h₃ : rad x i ≤ 2 * k * ‖x i - x j‖ := by
    apply max_le <;> nlinarith only [hk,hs',hx,norm_sub_norm_le (x i) (x j)]
  have h₄ : ‖x i - x j‖ ≤ 2 * k * rad x i := by
    nlinarith only [hk,hx,rad_ge x i,rad_one x i,norm_sub_le (x i) (x j)]
  unfold rate
  constructor
  · linarith only [mul_le_mul h₃ h₁ (rad_pos _ _).le (by positivity)]
  · linarith only [mul_le_mul h₄ h₂ (norm_nonneg _) (mul_nonneg (by positivity) (rad_pos _ _).le)]

def productConst (k : ℕ) : ℝ := ((4 * (k : ℝ)) * (4 * k)) ^ 2

theorem product_cover [DecidableEq ι] (hk : 1 ≤ k) (hx : JointReference x y k) (hy : JointReference y x k)
    (labels : Labels x y q C) :
    ∃ S : Finset (Finset ι), S.card ≤ k*C + 1 ∧ (∀ i, ∃ s ∈ S, i ∈ s) ∧
      ∀ s ∈ S, Fits (rate x y) (productConst k) s := by
  let B := (4 * (k : ℝ))
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hB : 1 ≤ B := by unfold B; linarith
  have hB' : 1 ≤ B*B := one_le_mul_of_one_le_of_one_le hB hB
  let big := fun i => 2 * (k : ℝ) < rad x i ∨ 2 * (k : ℝ) < rad y i
  let A := univ.filter big
  have hp (i : ι) (hi : i ∈ A) :
      ∃ S : Finset ι, Fintype.card ι ≤ k * S.card ∧
        ∀ j ∈ S, rate x y i ≤ B * (‖x i - x j‖ * ‖y i - y j‖) ∧
          ‖x i - x j‖ * ‖y i - y j‖ ≤ B * rate x y i := by
    rcases (mem_filter.mp hi).2 with h | h
    · simpa only [rate_comm y x,mul_comm ‖y i - y _‖] using far_product hk' hy h
    · exact far_product hk' hx h
  choose! p hs hp' using hp
  have share (i) (hi : i ∈ A) (j) (hj : j ∈ p i) (a) (ha : a ∈ A)
      (b) (hb : b ∈ p a) (he : q i j = q a b) : rate x y i ≤ B*B * rate x y a := by
    refine (hp' i hi j hj).1.trans ?_
    rw [labels.same i j a b he, mul_assoc B B]
    exact mul_le_mul_of_nonneg_left (hp' a ha b hb).2 (by linarith)
  obtain ⟨S,hc,hcover,hfit⟩ :=
    range_cover hB' (fun i => (rate_pos x y i).le) labels p hs share
  refine ⟨insert Aᶜ S,(card_insert_le _ _).trans (Nat.add_le_add_right hc _),?_,?_⟩
  · intro i
    by_cases hi : i ∈ A
    · obtain ⟨s,hs',his⟩ := mem_biUnion.mp (hcover hi)
      exact ⟨s,mem_insert_of_mem hs',his⟩
    exact ⟨_,mem_insert_self _ _,mem_compl.mpr hi⟩
  · intro s h
    rw [productConst,sq]
    rcases mem_insert.mp h with rfl | h
    · intro i hi j _
      have hsmall : ¬big i := fun he => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,he⟩)
      unfold big at hsmall
      push Not at hsmall
      have hj : 1 ≤ rate x y j := one_le_mul_of_one_le_of_one_le (rad_one _ _) (rad_one _ _)
      change rate x y i ≤ (B*B)*(B*B)*rate x y j
      exact (mul_le_mul (hsmall.1.trans (by unfold B; linarith : 2 * (k : ℝ) ≤ B))
        (hsmall.2.trans (by unfold B; linarith)) (rad_pos _ _).le (by linarith)).trans
          ((le_mul_of_one_le_right (by linarith : 0 ≤ B*B) hB').trans
            (le_mul_of_one_le_right (by positivity) hj))
    · exact (hfit _ h).2

end
end Erdos657.Charts
