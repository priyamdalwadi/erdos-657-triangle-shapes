import Erdos657.Bins
import Erdos657.Incidence

/-!
# Circle concentration for binned displacements

Every two translates of a fixed circle have at most two common points.
Counting these intersections controls the mass in each probability bin.
-/

namespace Erdos657.Lower

noncomputable section

open Finset Real Erdos657.Incidence

section Counting

variable {α β : Type*}

private theorem filter_count (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (S.filter p).card = ∑ x ∈ S, if p x then 1 else 0 := by simp

theorem incidence_sq (P : Finset α) (U : Finset β) (p : α → β → Prop)
    [∀ x, DecidablePred (p x)] [DecidableEq β] (hu : U.card ≤ P.card)
    (inter : ∀ y ∈ U, ∀ z ∈ U, y ≠ z → ∀ S : Finset α, S ⊆ P →
      (∀ x ∈ S, p x y ∧ p x z) → S.card ≤ 2) :
    ((P ×ˢ U).filter fun a => p a.1 a.2).card ^ 2 ≤ 3 * P.card ^ 2 * U.card := by
  classical
  let count := fun x => (U.filter (p x)).card
  have h₁ : ((P ×ˢ U).filter fun a => p a.1 a.2).card = ∑ x ∈ P, count x := by
    rw [filter_count, sum_product]
    exact sum_congr rfl fun x _ => (filter_count U (p x)).symm
  have h₂ : (∑ x ∈ P, count x ^ 2) ≤ U.card * (U.card * 2 + P.card) := by
    have point (x) : count x ^ 2 = ∑ y ∈ U, ∑ z ∈ U, if p x y ∧ p x z then 1 else 0 := by
      unfold count
      rw [sq, ← card_product, ← sum_product' U U (fun y z => if p x y ∧ p x z then 1 else 0)]
      have he : (U.filter (p x) ×ˢ U.filter (p x)) =
          ((U ×ˢ U).filter fun yz => p x yz.1 ∧ p x yz.2) := by
        ext yz
        simp only [mem_filter, mem_product]
        tauto
      rw [he, filter_count]
    simp_rw [point]
    rw [sum_comm]
    calc
      _ ≤ ∑ y ∈ U, (U.card * 2 + P.card) := by
        apply sum_le_sum
        intro y hy
        rw [sum_comm]
        calc
          _ ≤ ∑ z ∈ U, (2 + if y = z then P.card else 0) := by
            apply sum_le_sum
            intro z hz
            rw [← filter_count P (fun x => p x y ∧ p x z)]
            by_cases he : y = z
            · rw [if_pos he]
              exact (card_filter_le _ _).trans (Nat.le_add_left _ _)
            · rw [if_neg he, add_zero]
              exact inter y hy z hz he _ (filter_subset _ _) (fun x hx => (mem_filter.mp hx).2)
          _ = _ := by simp [sum_add_distrib,hy]
      _ = _ := by simp
  rw [h₁]
  have h := sum_mul_sq_le_sq_mul_sq P (fun _ => (1 : ℕ)) count
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one] at h
  refine (h.trans (Nat.mul_le_mul_left _ h₂)).trans ?_
  calc
    _ ≤ P.card * (U.card * (P.card * 2 + P.card)) := by gcongr
    _ = _ := by ring

end Counting

variable {K : Subfield ℝ} {P U : Finset (Plane K)}

def embed (z : Plane K) : ℂ := ⟨z.1.val, z.2.val⟩

theorem embed_injective : Function.Injective (embed (K := K)) := by
  intro x y h
  exact Prod.ext (Subtype.ext (congrArg Complex.re h)) (Subtype.ext (congrArg Complex.im h))

theorem embed_sub (x y : Plane K) : embed (x-y) = embed x - embed y := rfl

theorem embed_sq (x y : Plane K) : ‖embed x - embed y‖ ^ 2 = (Heron.sq (x-y)).val := by
  rw [Complex.sq_norm, ← embed_sub]
  simp [embed, Complex.normSq_apply, Heron.sq, sq]

def circles (c : ℂ) (r : ℝ) (x : Plane K) := ‖embed x - c‖ = r

instance (c : ℂ) (r : ℝ) : DecidablePred (circles (K := K) c r) :=
  fun x => inferInstanceAs (Decidable (‖embed x - c‖ = r))

theorem circles_inter (two : TwoCircles) (hu : U ⊆ P) (c : ℂ) (r : ℝ) :
    ((P ×ˢ U).filter fun t => circles c r (t.1 - t.2)).card ^ 2 ≤
      3 * P.card ^ 2 * U.card := by
  apply incidence_sq P U (fun x y => circles c r (x-y)) (card_le_card hu)
  intro y _ z _ hyz S _ h
  rw [← card_image_of_injective S embed_injective]
  apply two _ (embed y + c) (embed z + c) r (fun e => hyz (embed_injective (add_right_cancel e)))
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  rw [← sub_sub, ← sub_sub, ← embed_sub, ← embed_sub]
  exact h x hx

theorem band_circle_sq (two : TwoCircles) (hu : U ⊆ P) (hne : U.Nonempty)
    (j : ℕ) (c : ℂ) (r : ℝ) :
    (((band P U j).filter (circles c r)).card : ℝ)^2 * U.card ≤ 3 * exp (j + 1 : ℝ)^2 := by
  let S := (band P U j).filter (circles c r)
  let T := (P ×ˢ U).filter fun t => circles c r (t.1 - t.2)
  let n := (P.card : ℝ)
  let m := (U.card : ℝ)
  have hn : 0 < n := by unfold n; exact_mod_cast card_pos.mpr (hne.mono hu)
  have hm : 0 < m := by unfold m; exact_mod_cast card_pos.mpr hne
  have lower (v) (hv : v ∈ S) : n * m ≤ exp (j + 1 : ℝ) * diffCount P U v := by
    have hb := (mem_filter.mp hv).1
    have hp := (gap_law (hne.mono hu) hne).1 _ (mem_filter.mp hb).1
    have h : -log (gapProb P U v) ≤ (j : ℝ) + 1 := by
      rw [← (mem_filter.mp hb).2]
      exact (Nat.lt_floor_add_one _).le
    have h' := exp_le_exp.mpr h
    rw [exp_neg, exp_log hp] at h'
    change ((diffCount P U v : ℝ) / (P ×ˢ U).card)⁻¹ ≤ _ at h'
    rw [card_product, Nat.cast_mul, inv_div] at h'
    have hd : 0 < (diffCount P U v : ℝ) := by
      change 0 < (diffCount P U v : ℝ) / ((P ×ˢ U).card : ℝ) at hp
      rw [card_product, Nat.cast_mul, lt_div_iff₀ (mul_pos hn hm), zero_mul] at hp
      exact hp
    exact (div_le_iff₀ hd).mp h'
  have hcard : ∑ v ∈ S, diffCount P U v ≤ T.card := by
    unfold diffCount
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_le_card fun p h => mem_filter.mpr
      ⟨(mem_filter.mp h).1, (mem_filter.mp (mem_filter.mp h).2).2⟩
  have htotal : (S.card : ℝ) * (n*m) ≤ exp (j + 1 : ℝ) * T.card := by
    have h := sum_le_sum lower
    rw [sum_const, nsmul_eq_mul, ← mul_sum, ← Nat.cast_sum] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (exp_pos _).le)
  have hsq : (T.card : ℝ)^2 ≤ 3 * n ^ 2 * m := by
    unfold T n m
    exact_mod_cast circles_inter two hu c r
  apply le_of_mul_le_mul_left _ (by positivity : 0 < n ^ 2 * m)
  calc
    _ = ((S.card : ℝ) * (n*m))^2 := by change n ^ 2 * m * ((S.card : ℝ)^2 * m) = _; ring
    _ ≤ (exp (j + 1 : ℝ) * T.card)^2 := pow_le_pow_left₀ (by positivity) htotal _
    _ = exp (j + 1 : ℝ)^2 * (T.card : ℝ)^2 := mul_pow _ _ _
    _ ≤ exp (j + 1 : ℝ)^2 * (3 * n ^ 2 * m) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

theorem index_bounds (hu : U ⊆ P) (hne : U.Nonempty) {i : ℕ}
    (hi : (band P U i).Nonempty) : log P.card ≤ (i : ℝ) + 1 ∧
      (i : ℝ) ≤ log P.card + log U.card := by
  obtain ⟨v,hv⟩ := hi
  obtain ⟨hmem, rfl⟩ := mem_filter.mp hv
  obtain ⟨hp,mass⟩ := gap_law (hne.mono hu) hne
  have hm : (0 : ℝ) < U.card := by exact_mod_cast card_pos.mpr hne
  have hn : (0 : ℝ) < P.card := by exact_mod_cast card_pos.mpr (hne.mono hu)
  have hcount : diffCount P U v ≤ U.card := by
    apply card_le_card_of_injOn Prod.snd (fun _ h => (mem_product.mp (mem_filter.mp h).1).2)
    rintro ⟨a,b⟩ h ⟨a',b'⟩ h' he
    change b = b' at he
    subst b'
    exact Prod.ext (sub_left_inj.mp ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)) rfl
  have hpos : 0 < diffCount P U v := by
    obtain ⟨p,hp',he⟩ := mem_image.mp hmem
    exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hp',he⟩⟩
  have h₁ := log_nonneg (show 1 ≤ (diffCount P U v : ℝ) by exact_mod_cast hpos)
  have h₂ := log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hcount)
  have h₃ : gapProb P U v ≤ 1 := by
    rw [← mass]
    exact single_le_sum (f := gapProb P U) (fun w hw => (hp w hw).le) hmem
  have h₄ : (bin P U v : ℝ) ≤ -log (gapProb P U v) :=
    Nat.floor_le (neg_nonneg.mpr (log_nonpos (hp _ hmem).le h₃))
  have h₅ : -log (gapProb P U v) < (bin P U v : ℝ) + 1 := Nat.lt_floor_add_one _
  have h₆ : log (gapProb P U v) = log (diffCount P U v) - (log P.card + log U.card) := by
    change log ((diffCount P U v : ℝ) / ((P ×ˢ U).card : ℝ)) = _
    rw [card_product, Nat.cast_mul, log_div (Nat.cast_pos.mpr hpos).ne' (by positivity),
      log_mul hn.ne' hm.ne']
  constructor <;> linarith only [h₁,h₂,h₄,h₅,h₆]

/-- Two bins whose indices differ by at most log of the number of pins
admit a common circle bound at their geometric mean scale. -/
theorem band_circle (two : TwoCircles) (hu : U ⊆ P) (hne : U.Nonempty)
    {i j : ℕ} (hi : (band P U i).Nonempty) (hj : (band P U j).Nonempty) :
    CircleBound ((band P U j).image embed) ⌈exp (((i : ℝ) + j) / 2 + 3)⌉₊ := by
  intro c r
  let S := (band P U j).filter (circles c r)
  let R := exp (((i : ℝ) + j) / 2 + 3)
  have hm : (0 : ℝ) < U.card := by exact_mod_cast card_pos.mpr hne
  have h := band_circle_sq two hu hne j c r
  have h' : (S.card : ℝ) ≤ R := by
    apply le_of_sq_le_sq _ (exp_pos _).le
    apply le_of_mul_le_mul_right _ hm
    refine h.trans ?_
    calc
      _ ≤ exp 2 * exp (j + 1 : ℝ)^2 := by
        exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (2 : ℝ)]) (sq_nonneg _)
      _ ≤ _ := by
        conv_rhs => rhs; rw [← exp_log hm]
        rw [sq, sq, ← exp_add, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
        linarith only [(index_bounds hu hne hi).1, (index_bounds hu hne hj).2]
  have hs : (((band P U j).image embed).filter fun x => ‖x-c‖ = r) = S.image embed := by
    ext z
    simp only [mem_filter, mem_image, S, circles]
    constructor
    · rintro ⟨⟨v,hv,rfl⟩,he⟩
      exact ⟨v,⟨hv,he⟩,rfl⟩
    · rintro ⟨v,⟨hv,he⟩,rfl⟩
      exact ⟨⟨v,hv,rfl⟩,he⟩
  rw [hs, card_image_of_injective _ embed_injective]
  exact (Nat.cast_le (α := ℝ)).mp (h'.trans (Nat.le_ceil R))

open Erdos657.Shapes

private theorem length_pos {r : K} (hr : r ∈ distances P) : (0 : ℝ) < r.val := by
  obtain ⟨hn,h⟩ := mem_erase.mp hr
  obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp h
  have hn' : (Heron.sq (x - y)).val ≠ 0 := fun e => hn (Subtype.ext e)
  rw [← embed_sq] at hn' ⊢
  exact lt_of_le_of_ne (sq_nonneg _) hn'.symm

theorem mixed_complex (A B P : Finset (Plane K)) :
    mixed P A B ≤ ((∑ r ∈ (distances P).image (fun d => sqrt d.val),
      (links (A.image embed) (B.image embed) r).card ^ 2 : ℕ) : ℝ) := by
  have inj : Set.InjOn (fun d : K => sqrt d.val) (distances P : Set K) := by
    intro r hr s hs he
    apply Subtype.ext
    exact (Real.sqrt_inj (length_pos hr).le (length_pos hs).le).mp he
  rw [sum_image inj, Nat.cast_sum]
  apply sum_le_sum
  intro r hr
  rw [Nat.cast_pow]
  apply pow_le_pow_left₀ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun p => (embed p.1, embed p.2))
  · rintro ⟨x,y⟩ h
    obtain ⟨hp,he⟩ := mem_filter.mp h
    have hxy : ‖embed x - embed y‖ ^ 2 = r.val := (embed_sq x y).trans (congrArg Subtype.val he)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ (mem_product.mp hp).1,
      mem_image_of_mem _ (mem_product.mp hp).2⟩, ?_, ?_⟩
    · change embed x ≠ embed y
      intro h
      have := length_pos hr
      rw [← hxy,h,sub_self,norm_zero] at this
      norm_num at this
    · exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt hxy)
  · intro p _ q _ he
    exact Prod.ext (embed_injective (congrArg Prod.fst he)) (embed_injective (congrArg Prod.snd he))

theorem mixed_comm (P A B : Finset (Plane K)) : mixed P A B = mixed P B A := by
  apply sum_congr rfl
  intro r _
  have h : (edges A B r).card = (edges B A r).card := by
    apply card_equiv (Equiv.prodComm _ _)
    rintro ⟨x,y⟩
    have he : Heron.sq (x-y) = Heron.sq (y-x) := by simp [Heron.sq]; ring
    change (x,y) ∈ edges A B r ↔ (y,x) ∈ edges B A r
    constructor
    · intro hp
      obtain ⟨hxy,hr⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hxy).symm, he.symm.trans hr⟩
    · intro hp
      obtain ⟨hxy,hr⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hxy).symm, he.trans hr⟩
  rw [h]

end
end Erdos657.Lower
