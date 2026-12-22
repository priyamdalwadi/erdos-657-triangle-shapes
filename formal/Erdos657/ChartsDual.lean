import Erdos657.ChartsPins

/-!
# Simultaneous non-dispersion for split field images

This is the two-pin argument for arbitrary injective coordinates with a
symmetric proper labeling. It uses the same triangle and edge estimates
as the local-place argument. The ground field may be transcendental.
-/

namespace Erdos657.Charts
open Finset Real Lower.LocalSites
open scoped Classical
noncomputable section

variable {ι Λ : Type*}

section Counting

variable {S : Finset ι} {f : ι → ℤ} {m : ℕ}

private theorem count_close (h : ∀ z, (S.filter fun i => f i = z).card ≤ m) (u : ℤ) :
    (S.filter fun i => |f i - u| ≤ 2).card ≤ 5 * m := by
  let D := Finset.Icc (u-2) (u+2)
  have hd : D.card = 5 := by unfold D; rw [Int.card_Icc]; omega
  have he : S.filter (fun i => |f i - u| ≤ 2) = S.filter fun i => f i ∈ D := by
    ext i
    simp only [D,mem_filter,mem_Icc,abs_le]
    apply and_congr_right
    intro _
    omega
  rw [he,← sum_card_fiberwise_eq_card_filter]
  exact (sum_le_sum (fun z (_ : z ∈ D) => h z)).trans_eq (by rw [sum_const,smul_eq_mul,hd])

private theorem charge [DecidableEq Λ] (h : ∀ z, (S.filter fun i => f i = z).card ≤ m)
    (D : Finset Λ) (A : Finset (ι × ι)) (tag : ι × ι → Λ) (pin : ι × ι → ι)
    (target : Λ → ℤ) (hd : ∀ e ∈ A, tag e ∈ D) (hs : ∀ e ∈ A, pin e ∈ S)
    (hc : ∀ e ∈ A, |f (pin e) - target (tag e)| ≤ 2)
    (hi : ∀ e ∈ A, ∀ a ∈ A, tag e = tag a → pin e = pin a → e = a) :
    A.card ≤ D.card * (5*m) := by
  have maps : Set.MapsTo tag (A : Set (ι × ι)) (D : Set Λ) := hd
  rw [card_eq_sum_card_fiberwise maps]
  calc
    _ ≤ ∑ _d ∈ D, 5 * m := by
      apply sum_le_sum
      intro d hd'
      refine le_trans ?_ (count_close h (target d))
      apply card_le_card_of_injOn pin
      · intro e he
        obtain ⟨he',rfl⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨hs e he',hc e he'⟩
      intro e he a ha heq
      obtain ⟨he',ht⟩ := mem_filter.mp he
      obtain ⟨ha',ht'⟩ := mem_filter.mp ha
      exact hi e he' a ha' (ht.trans ht'.symm) heq
    _ = _ := by rw [sum_const,smul_eq_mul]

private theorem three_readings {F : ι → ι → ℤ} (hf : Scale F) {i j : ι} (h : i ≠ j)
    (k : ι) (u : ℤ) (he : |F i j - u| ≤ 1) :
    |F i k - F j k| ≤ 2 ∨ |F i k - u| ≤ 2 ∨ |F j k - u| ≤ 2 := by
  rw [abs_le] at he
  rw [abs_le,abs_le,abs_le]
  rcases le_total (F i k) (F i j) with ha|ha
  · have hh := hf.compare i j k h ha
    rw [abs_le,abs_le] at hh
    omega
  by_cases hik : i = k
  · rw [← hik,hf.symm j i]
    omega
  have hh := hf.compare i k j hik ha
  rw [abs_le,abs_le,hf.symm k j] at hh
  omega

end Counting

variable [Fintype ι] [DecidableEq ι] [DecidableEq Λ]
  {x y : ι → ℂ} {q : ι → ι → Λ} {C H J : ℕ}

def EitherBin (x y : ι → ℂ) (H J : ℕ) : Prop :=
  ∀ u v : ι, ∀ S : Finset ι, Fintype.card ι < S.card * H → ∃ z : ℤ,
    Fintype.card ι ≤ (S.filter fun i => mark x i u = z).card * J ∨
    Fintype.card ι ≤ (S.filter fun i => mark y i v = z).card * J

omit [DecidableEq ι] in
theorem EitherBin.swap (h : EitherBin x y H J) : EitherBin y x H J := by
  intro u v S hs
  obtain ⟨z,hz⟩ := h v u S hs
  exact ⟨z,hz.symm⟩

omit [DecidableEq ι] in
theorem target_reading (labels : Labels x y q C) (hx : Function.Injective x)
    (hy : Function.Injective y) (k : ι) :
    ∃ c : Λ → ℤ, ∀ i j, i ≠ j →
      |c (q i j) - (mark x i j + mark y i j)| ≤ 1 := by
  let _ : Nonempty (ι × ι) := ⟨(k,k)⟩
  let tag := fun p : ι × ι => q p.1 p.2
  let r := Function.invFun tag
  refine ⟨fun d => ⌊log (‖x (r d).1 - x (r d).2‖ * ‖y (r d).1 - y (r d).2‖)⌋,?_⟩
  intro i j hij
  have hr : tag (r (q i j)) = q i j := Function.apply_invFun_apply (f := tag) (a := (i,j))
  have hx' := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx.ne hij.symm))
  have hy' := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hy.ne hij.symm))
  dsimp only [mark]
  rw [labels.same _ _ i j hr,norm_sub_rev (x i),norm_sub_rev (y i),log_mul hx' hy',abs_le]
  have h₁ := Int.le_floor_add (log ‖x j - x i‖) (log ‖y j - y i‖)
  have h₂ := Int.le_floor_add_floor (log ‖x j - x i‖) (log ‖y j - y i‖)
  omega

private theorem edges_bound (labels : Labels x y q C) (symm : ∀ i j, q i j = q j i)
    (hx : Function.Injective x) (hy : Function.Injective y) (k : ι)
    {S : Finset ι} {m : ℕ} (h : ∀ z, (S.filter fun i => mark x i k = z).card ≤ m)
    (z : ℤ) :
    (S.offDiag.filter fun e => mark y e.1 e.2 = z).card ≤
      (Fintype.card ι + 2 * (C * Fintype.card ι)) * (5*m) := by
  obtain ⟨c,hc⟩ := target_reading labels hx hy k
  let f := fun i => mark x i k
  let r := fun d => c d - z
  let tag := fun p : ι × ι => q p.1 p.2
  let D := (univ ×ˢ univ).image tag
  let T := S.offDiag.filter fun p => mark y p.1 p.2 = z
  let A := T.filter fun p => |f p.1 - f p.2| ≤ 2
  let B := T.filter fun p => |f p.1 - r (tag p)| ≤ 2
  let E := T.filter fun p => |f p.2 - r (tag p)| ≤ 2
  have ends (p) (hp : p ∈ T) : p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 :=
    mem_offDiag.mp (mem_filter.mp hp).1
  have memD (p : ι × ι) : tag p ∈ D :=
    mem_image.mpr ⟨p,mem_product.mpr ⟨mem_univ _,mem_univ _⟩,rfl⟩
  have sub : T ⊆ A ∪ (B ∪ E) := by
    intro p hp
    have hw := hc p.1 p.2 (ends p hp).2.2
    rw [(mem_filter.mp hp).2,abs_le] at hw
    have hread : |mark x p.1 p.2 - r (tag p)| ≤ 1 := by
      unfold r tag
      rw [abs_le]
      omega
    have hcases := three_readings (scale_complex hx) (ends p hp).2.2 k _ hread
    simp only [A,B,E,mem_union,mem_filter,hp,true_and]
    exact hcases
  have hA : A.card ≤ S.card * (5*m) :=
    charge h S A Prod.snd Prod.fst f
      (fun _ hp => (ends _ (mem_filter.mp hp).1).2.1)
      (fun _ hp => (ends _ (mem_filter.mp hp).1).1)
      (fun _ hp => (mem_filter.mp hp).2) (fun _ _ _ _ he he' => Prod.ext he' he)
  have hB : B.card ≤ D.card * (5*m) := by
    refine charge h D B tag Prod.fst r (fun p _ => memD p)
      (fun _ hp => (ends _ (mem_filter.mp hp).1).1) (fun _ hp => (mem_filter.mp hp).2) ?_
    intro p _ a _ he he'
    unfold tag at he
    rw [he'] at he
    exact Prod.ext he' (labels.inj _ he)
  have hE : E.card ≤ D.card * (5*m) := by
    refine charge h D E tag Prod.snd r (fun p _ => memD p)
      (fun _ hp => (ends _ (mem_filter.mp hp).1).2.1) (fun _ hp => (mem_filter.mp hp).2) ?_
    intro p _ a _ he he'
    unfold tag at he
    rw [he',symm p.1 a.2,symm a.1 a.2] at he
    exact Prod.ext (labels.inj _ he) he'
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  calc
    _ ≤ S.card * (5*m) + (D.card * (5*m) + D.card * (5*m)) :=
      Nat.add_le_add hA ((card_union_le _ _).trans (Nat.add_le_add hB hE))
    _ = (S.card + 2 * D.card) * (5*m) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add (card_le_univ _) (Nat.mul_le_mul_left _ labels.small))

def pinBound (C H J : ℕ) := J + 2 * (1+2*C) * 5 * (3*J*(8*2^2)) * H^2

theorem individual_pin (labels : Labels x y q C) (symm : ∀ i j, q i j = q j i)
    (hx : Function.Injective x) (hy : Function.Injective y) (hn : H ≤ Fintype.card ι)
    (h : EitherBin x y (H * (32*2^2)) J) : PinnedBins x H (pinBound C H J) := by
  intro u S _ hs
  rw [card_univ] at hs ⊢
  have hs' : 2 ≤ S.card := by
    by_contra! he
    exact hs.not_ge ((Nat.mul_le_mul_right H (show S.card ≤ 1 by omega)).trans
      (by simpa using hn))
  let count := fun z => (S.filter fun i => mark x i u = z).card
  obtain ⟨a,_,ha⟩ := exists_max_image S (fun i => count (mark x i u)) (card_pos.mp (by omega))
  let m := count (mark x a u)
  have hm (z) : (S.filter fun i => mark x i u = z).card ≤ m := by
    rcases (S.filter fun i => mark x i u = z).eq_empty_or_nonempty with he | ⟨i,hi⟩
    · simp [he]
    obtain ⟨hi',rfl⟩ := mem_filter.mp hi
    exact ha i hi'
  refine ⟨mark x a u,?_⟩
  by_cases hbig : Fintype.card ι ≤ m * J
  · exact hbig.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have hpin (v : ι) (_ : v ∈ S) : Clumped S (fun i => mark y i v) (32*2^2) J := by
    intro T ht ht'
    have hw : Fintype.card ι < T.card * (H * (32*2^2)) :=
      hs.trans_le ((Nat.mul_le_mul_right H ht'.le).trans_eq (by ring))
    obtain ⟨z,hz|hz⟩ := h u v T hw
    · have hle := (card_le_card (filter_subset_filter (fun i => mark x i u = z) ht)).trans (hm z)
      exact (hbig (hz.trans (Nat.mul_le_mul_right _ hle))).elim
    · exact ⟨z,(card_le_univ S).trans hz⟩
  have edge := from_pins (mark y) (scale_complex hy).compare hs' (H := 2) hpin
  have hpos : 0 < S.offDiag.card := by
    rw [offDiag_card]
    exact Nat.sub_pos_of_lt (by nlinarith)
  obtain ⟨z,hz⟩ := edge S.offDiag Subset.rfl (by omega)
  have ht := edges_bound labels symm hx hy u hm z
  have hl : S.card ^ 2 ≤ 2 * S.offDiag.card := by
    rw [offDiag_card,sq]
    nlinarith [Nat.sub_add_cancel (show S.card ≤ S.card*S.card by nlinarith)]
  have hn' : 0 < Fintype.card ι := lt_of_lt_of_le (by omega : 0 < S.card) (card_le_univ _)
  apply Nat.le_of_mul_le_mul_left _ hn'
  calc
    _ ≤ S.card^2 * H^2 := by rw [← sq,← mul_pow]; exact Nat.pow_le_pow_left hs.le _
    _ ≤ 2 * S.offDiag.card * H^2 := Nat.mul_le_mul_right _ hl
    _ ≤ 2 * (((Fintype.card ι + 2 * (C * Fintype.card ι)) * (5*m)) * (3*J*(8*2^2))) * H^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hz.trans (Nat.mul_le_mul_right _ ht)))
    _ = Fintype.card ι * (m * (2*(1+2*C)*5*(3*J*(8*2^2))*H^2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

/-- Only simultaneous dispersion at two possibly different pins must be
excluded. This concerns the complex images of the framed coordinates. -/
def DualSplit : Prop :=
  ∀ C : ℕ, ∃ F : ℕ → ℕ, ∀ R : ℕ, ∃ n₀ : ℕ,
    ∀ P : Finset Core.Point, n₀ ≤ P.card → Reduction.Proper P →
    (Shapes.distances P).card ≤ C * P.card → ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card →
    ∀ o e : G, e ≠ o →
    let Q := Core.array o e
    ∀ f : Core.Image Q, ∀ h : ℕ, 0 < h → h ≤ R →
      EitherBin (fun i => f (Core.split Q i).1) (fun i => f (Core.split Q i).2) h (F h)

theorem split_of_dual (dual : DualSplit) : SplitPins := by
  intro C
  obtain ⟨F,hF⟩ := dual C
  refine ⟨fun h => pinBound (2*C+1) h (F (h * (32*2^2))),?_⟩
  intro R
  obtain ⟨n₀,hd⟩ := hF (R*(32*2^2))
  refine ⟨n₀+2*R,?_⟩
  intro P hn hp hc G hG hl o e he Q f h hh hr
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
  have hx : Function.Injective x := fun i j heq => hneq i j (.inl heq)
  have hy : Function.Injective y := fun i j heq => hneq i j (.inr heq)
  have hs (i j : G) : d i j = d j i := Core.d_symm _ _
  have hg : h ≤ Fintype.card G := by rw [Fintype.card_coe]; omega
  have alt := hd P (by omega) hp hc G hG hl o e he f (h * (32*2^2))
    (by positivity) (Nat.mul_le_mul_right _ hr)
  exact ⟨individual_pin labels hs hx hy hg alt,individual_pin labels.swap hs hy hx hg alt.swap⟩

theorem regular_of_dual (dual : DualSplit) (graph : GraphExclusion) :
    Derivative.RegularCharts := regular_of_pins (split_of_dual dual) graph

end
end Erdos657.Charts
