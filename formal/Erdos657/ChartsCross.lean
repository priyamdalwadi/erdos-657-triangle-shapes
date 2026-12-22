import Erdos657.ChartsDual
import Erdos657.LocalSitesMedian

/-!
# Reduction to opposite orders for the two split coordinates

If two large rectangles are aligned in both orders, the upper rectangle
has a substantial level of the sum of the bins. On that level the two
orders are reversed. This uses only the finite proper labeling.
-/

namespace Erdos657.Charts
open Finset Lower.LocalSites
open scoped Classical

variable {ι Λ : Type*}

def Higher (a : ι → ℤ) (U V : Finset ι) :=
  ∀ i ∈ U, ∀ j ∈ V, a j + 2 < a i

def Opposite [Fintype ι] (x y : ι → ℂ) (H J : ℕ) : Prop :=
  ∀ u v : ι, ∀ U V : Finset ι, u ∉ U → u ∉ V → v ∉ U → v ∉ V →
    Fintype.card ι ≤ H * U.card → Fintype.card ι ≤ H * V.card →
    Higher (fun i => mark x i u) U V → Higher (fun i => mark y i v) V U →
      ∃ z : ℤ, Fintype.card ι ≤ (U.filter fun i => mark x i u = z).card * J

private theorem dominant {F : ι → ι → ℤ} (s : Scale F) {i j k : ι}
    (hi : i ≠ k) (hj : j ≠ k) (h : F j k + 2 < F i k) :
    |F i j - F i k| ≤ 1 := by
  have hij : i ≠ j := by rintro rfl; omega
  have h₁ := s.triangle i j k hij hi hj
  have h₂ := s.triangle i k j hi hij hj.symm
  rw [s.symm k j] at h₂
  rw [abs_le]
  omega

def price (C T : ℕ) := 7 * C * T^2

variable [Fintype ι] [DecidableEq ι] [DecidableEq Λ]
  {x y : ι → ℂ} {q : ι → ι → Λ} {C H J : ℕ}

omit [DecidableEq ι] in
private theorem level (labels : Labels x y q C) (hx : Function.Injective x)
    (hy : Function.Injective y) {u v : ι} {U V : Finset ι} {T : ℕ}
    (hu : u ∉ U) (hu' : u ∉ V) (hv : v ∉ U) (hv' : v ∉ V)
    (hU : Fintype.card ι ≤ T * U.card) (hV : Fintype.card ι ≤ T * V.card)
    (ha : Higher (fun i => mark x i u) U V) (hb : Higher (fun i => mark y i v) U V) :
    ∃ W ⊆ U, Fintype.card ι ≤ price C T * W.card ∧
      ∀ i ∈ W, ∀ j ∈ W, mark x i u + mark y i v = mark x j u + mark y j v := by
  obtain ⟨c,hc⟩ := target_reading labels hx hy u
  let f := fun i => mark x i u + mark y i v
  let tag := fun p : ι × ι => q p.1 p.2
  let D := (univ ×ˢ univ).image tag
  let n := Fintype.card ι
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨u⟩
  have hne : U.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (hn.trans_le hU))
  let count := fun z => (U.filter fun i => f i = z).card
  obtain ⟨z,_,hz⟩ := exists_max_image (U.image f) count (hne.image _)
  let W := U.filter fun i => f i = z
  have hmax (e : ℤ) : (U.filter fun i => f i = e).card ≤ W.card := by
    by_cases he : e ∈ U.image f
    · exact hz e he
    have h₀ : U.filter (fun i => f i = e) = ∅ :=
      filter_eq_empty_iff.mpr fun i hi h => he (mem_image.mpr ⟨i,hi,h⟩)
    simp [h₀]
  have bound (d : Λ) : ((U ×ˢ V).filter fun p => tag p = d).card ≤ 7 * W.card := by
    let I := Icc (c d-3) (c d+3)
    have hI : I.card = 7 := by unfold I; rw [Int.card_Icc]; omega
    have hbound : (U.filter fun i => f i ∈ I).card ≤ 7 * W.card := by
      rw [← sum_card_fiberwise_eq_card_filter]
      exact (sum_le_sum (fun e (_ : e ∈ I) => hmax e)).trans_eq
        (by rw [sum_const,smul_eq_mul,hI])
    refine le_trans ?_ hbound
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨i,j⟩ hij
      obtain ⟨hp,hd⟩ := mem_filter.mp hij
      obtain ⟨hi,hj⟩ := mem_product.mp hp
      have h₁ := dominant (scale_complex hx) (ne_of_mem_of_not_mem hi hu)
        (ne_of_mem_of_not_mem hj hu') (ha i hi j hj)
      have h₂ := dominant (scale_complex hy) (ne_of_mem_of_not_mem hi hv)
        (ne_of_mem_of_not_mem hj hv') (hb i hi j hj)
      have hne' : i ≠ j := by
        have h : mark x j u + 2 < mark x i u := ha i hi j hj
        rintro rfl
        omega
      have h₃ := hc i j hne'
      change q i j = d at hd
      rw [hd] at h₃
      refine mem_filter.mpr ⟨hi,?_⟩
      change f i ∈ I
      rw [mem_Icc]
      simp only [mark,abs_le,f] at h₁ h₂ h₃ ⊢
      omega
    intro p hp a ha he
    have ht := (mem_filter.mp hp).2.trans (mem_filter.mp ha).2.symm
    unfold tag at ht
    rw [he] at ht
    exact Prod.ext he (labels.inj _ ht)
  have hmaps : Set.MapsTo tag (↑(U ×ˢ V)) ↑D :=
    fun p _ => mem_image.mpr ⟨p,mem_product.mpr ⟨mem_univ _,mem_univ _⟩,rfl⟩
  have total : U.card * V.card ≤ (C * n) * (7 * W.card) := by
    rw [← card_product,card_eq_sum_card_fiberwise hmaps]
    refine (sum_le_sum fun d _ => bound d).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ labels.small
  refine ⟨W,filter_subset _ _,?_,fun _ hi _ hj =>
    (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm⟩
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ ≤ (T*U.card)*(T*V.card) := Nat.mul_le_mul hU hV
    _ = T^2 * (U.card*V.card) := by ring
    _ ≤ T^2 * (C*n*(7*W.card)) := Nat.mul_le_mul_left _ total
    _ = _ := by unfold price; ring

def fraction (C H : ℕ) := 16*H + 8 * price C (16*H) + 1

def expense (C H J : ℕ) := 16 * fraction C H + J + 1

theorem either_of_opposite (labels : Labels x y q C) (hx : Function.Injective x)
    (hy : Function.Injective y) (hn : expense C H J ≤ Fintype.card ι)
    (hsize : 4*H ≤ Fintype.card ι) (h : Opposite x y (fraction C H) J) :
    EitherBin x y H (expense C H J) := by
  intro u v S hs
  by_contra! bad
  let n := Fintype.card ι
  let A := fraction C H
  let L := expense C H J
  let M := n / L
  have ha : 0 < A := by unfold A fraction; omega
  have hl : 0 < L := by unfold L expense; omega
  have hm : 0 < M := Nat.div_pos hn hl
  have ht : 16*H ≤ A := by unfold A fraction; omega
  have hb : 8 * price C (16*H) ≤ A := by unfold A fraction; omega
  have hM : 16*A*M ≤ n :=
    (Nat.mul_le_mul_right _ (by unfold L expense A; omega : 16*A ≤ L)).trans (Nat.mul_div_le _ _)
  have big {U : Finset ι} (hu : n ≤ A*U.card) : 16*M ≤ U.card := by
    apply Nat.le_of_mul_le_mul_left _ ha
    rw [show A*(16*M) = 16*A*M by ring]
    exact hM.trans hu
  let R := (S.erase u).erase v
  have rs : R ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have ru : u ∉ R := fun e => notMem_erase _ _ (mem_of_mem_erase e)
  have rv : v ∉ R := notMem_erase _ _
  have nr : n ≤ 2*H*R.card := by
    have cut (W : Finset ι) (i : ι) : W.card ≤ (W.erase i).card + 1 := by
      by_cases hi : i ∈ W
      · exact (card_erase_add_one hi).symm.le
      simp [hi]
    have hs' : S.card ≤ R.card + 2 := by
      have h₁ := cut S u
      have h₂ := cut (S.erase u) v
      unfold R
      omega
    unfold n
    linarith only [Nat.mul_le_mul_right H hs',hs,hsize]
  let a := fun i => mark x i u
  let b := fun i => mark y i v
  have few {U : Finset ι} {f : ι → ℤ} (hu : U ⊆ S)
      (hf : ∀ z, (S.filter fun i => f i = z).card * L < n) (z : ℤ) :
      (U.filter fun i => f i = z).card ≤ M :=
    (Nat.le_div_iff_mul_le hl).mpr
      ((Nat.mul_le_mul_right _ (card_le_card (filter_subset_filter _ hu))).trans (hf z).le)
  have opp (U V : Finset ι) (hu : U ⊆ R) (hv : V ⊆ R) (hu' : n ≤ A*U.card)
      (hv' : n ≤ A*V.card) (hab : Higher a U V)
      (hba : ∀ i ∈ U, ∀ j ∈ V, b i + 2 < b j) : False := by
    obtain ⟨z,hz⟩ := h u v U V (fun e => ru (hu e)) (fun e => ru (hv e))
      (fun e => rv (hu e)) (fun e => rv (hv e)) hu' hv' hab
      (fun j hj i hi => hba i hi j hj)
    exact (bad z).1.not_ge (hz.trans (Nat.mul_le_mul
      (card_le_card (filter_subset_filter _ (hu.trans rs))) (by unfold expense; omega)))
  obtain ⟨X,hX,Y,hY,h₁,h₂,h₃,h₄⟩ :=
    median_split (a := a) (b := b) hm
      (big (nr.trans (Nat.mul_le_mul_right _ (by omega : 2*H ≤ A))))
      (few rs (fun z => (bad z).1)) (few rs (fun z => (bad z).2))
  have step {i : ℕ} (hi : R.card ≤ 8*i) : n ≤ 16*H*i :=
    nr.trans ((Nat.mul_le_mul_left _ hi).trans_eq (by ring))
  rcases h₄ with same|rev
  · obtain ⟨W,hw,hw',he⟩ := level labels hx hy (fun e => ru (hX e))
      (fun e => ru (hY e)) (fun e => rv (hX e)) (fun e => rv (hY e))
      (step h₁) (step h₂) h₃ same
    have wr := hw.trans hX
    obtain ⟨U,hu,V,hv,hu',hv',ha',hb'⟩ :=
      median_split_constant (a := a) (b := b) hm
        (big (hw'.trans (Nat.mul_le_mul_right _ (by omega : price C (16*H) ≤ A))))
        (few (wr.trans rs) (fun z => (bad z).1)) he
    have size {i : ℕ} (hi : W.card ≤ 8*i) : n ≤ A*i := by
      calc
        _ ≤ price C (16*H) * (8*i) := hw'.trans (Nat.mul_le_mul_left _ hi)
        _ = (8 * price C (16*H))*i := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hb
    exact opp U V (hu.trans wr) (hv.trans wr) (size hu') (size hv') ha' hb'
  exact opp X Y hX hY ((step h₁).trans (Nat.mul_le_mul_right _ ht))
    ((step h₂).trans (Nat.mul_le_mul_right _ ht)) h₃ rev

def CrossedSplit : Prop :=
  ∀ C H : ℕ, ∃ J n₀ : ℕ,
    ∀ P : Finset Core.Point, n₀ ≤ P.card → Reduction.Proper P →
    (Shapes.distances P).card ≤ C * P.card → ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card →
    ∀ o e : G, e ≠ o →
    let Q := Core.array o e
    ∀ f : Core.Image Q,
      Opposite (fun i => f (Core.split Q i).1) (fun i => f (Core.split Q i).2) H J

theorem dual_of_crossed (cross : CrossedSplit) : DualSplit := by
  intro C
  choose J n₀ h using fun H => cross C (fraction (2*C+1) H)
  let N := fun H => 2 * (n₀ H + expense (2*C+1) H (J H) + 4*H)
  refine ⟨fun H => expense (2*C+1) H (J H), fun R => ⟨(range (R+1)).sup N,?_⟩⟩
  intro P hn hp hc G hG hl o e he Q f H _ hr
  have hsize : N H ≤ P.card := (le_sup (f := N) (mem_range.mpr (Nat.lt_succ_of_le hr))).trans hn
  unfold N at hsize
  let x := fun i => f (Core.split Q i).1
  let y := fun i => f (Core.split Q i).2
  let d := fun i j : G => Core.d i j
  have labels : Labels x y d (2*C+1) := by
    have lab := image_labels hp hc hG hl he f (1,1) (0,0)
    simpa only [Core.row,Function.comp_apply,Rigidity.normalize,one_mul,add_zero] using lab
  have hneq (i j : G) (hxy : x i = x j ∨ y i = y j) : i = j := by
    have hz : Rigidity.distSq (Core.split Q i) (Core.split Q j) =
        Rigidity.distSq (Core.split Q i) (Core.split Q i) := by
      apply f.injective
      simp only [Rigidity.distSq,map_mul,map_sub]
      unfold x y at hxy
      rcases hxy with hxy | hxy <;> simp [hxy]
    exact (labels.inj i ((Core.split_eq he i j i i).mp hz)).symm
  exact either_of_opposite labels (fun i j heq => hneq i j (.inl heq))
    (fun i j heq => hneq i j (.inr heq)) (by rw [Fintype.card_coe]; omega)
    (by rw [Fintype.card_coe]; omega) (h H P (by omega) hp hc G hG hl o e he f)

theorem regular_of_crossed (cross : CrossedSplit) (graph : GraphExclusion) :
    Derivative.RegularCharts := regular_of_dual (dual_of_crossed cross) graph

end Erdos657.Charts
