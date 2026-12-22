import Erdos657.PackingEnergy

/-!
# Finite centering on large motion domains

Suppose a linear combination of the residuals on a match can also be
written as an affine function of the two common means. Testing on each
side by the constant and both means then bounds the full squared error.
Doing this on both orders of the target edge gives the signed estimates
of `structure/COMPLEX.md`, §§3–4.
-/

namespace Erdos657.Packing
open Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {ι γ J Λ : Type*}

/-- The two lists of matched sites correspond by mutually inverse maps. -/
structure Paired (G : Finset γ) (S T : γ → Finset ι) (a b : γ → ι → ι) : Prop where
  forward : ∀ g ∈ G, ∀ x ∈ S g, a g x ∈ T g
  backward : ∀ g ∈ G, ∀ y ∈ T g, b g y ∈ S g
  left : ∀ g ∈ G, ∀ x ∈ S g, b g (a g x) = x
  right : ∀ g ∈ G, ∀ y ∈ T g, a g (b g y) = y

variable {U : Finset ι} {G : Finset γ} {S T : γ → Finset ι} {a b : γ → ι → ι}
  {d : ι → ι → Λ} {I : Finset J} {u : J → ι → ℂ}

/-- No independent hypotheses about the inverse family are necessary.
Label preservation and pin injectivity give injectivity on each source. -/
theorem Motions.exists_paired (s : Motions U d G S a)
    (pin : ∀ x ∈ U, Set.InjOn (d x) U) :
    ∃ (T : γ → Finset ι) (b : γ → ι → ι), Motions U d G T b ∧ Paired G S T a b := by
  let T (g : γ) := (S g).image (a g)
  let b (g : γ) (y : ι) := if h : ∃ x ∈ S g, a g x = y then h.choose else y
  have inj (g : γ) (hg : g ∈ G) : Set.InjOn (a g) (S g) := by
    intro x hx y hy heq
    apply pin _ (s.source g hg hx) (s.source g hg hx) (s.source g hg hy)
    rw [← s.preserve g hg x hx x hx, ← s.preserve g hg x hx y hy, heq]
  have inv (g : γ) (y : ι) (hy : y ∈ T g) : b g y ∈ S g ∧ a g (b g y) = y := by
    have h : ∃ x ∈ S g, a g x = y := mem_image.mp hy
    simp only [b, dif_pos h]
    exact h.choose_spec
  have pair : Paired G S T a b := by
    refine ⟨fun g _ x hx => mem_image_of_mem _ hx, fun g _ y hy => (inv g y hy).1, ?_,
      fun g _ y hy => (inv g y hy).2⟩
    intro g hg x hx
    obtain ⟨h,h'⟩ := inv g (a g x) (mem_image_of_mem _ hx)
    exact inj g hg h hx h'
  refine ⟨T, b, ⟨?_, ?_, ?_, ?_⟩, pair⟩
  · intro g hg y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact s.target g hg x hx
  · exact fun g hg y hy => s.source g hg (inv g y hy).1
  · intro g hg x hx y hy
    rw [← s.preserve g hg _ (inv g x hx).1 _ (inv g y hy).1,
      (inv g x hx).2, (inv g y hy).2]
  · intro g hg k hk x hx y hy hxy hxk hyk ex ey
    have hne : b g x ≠ b g y := fun h => hxy
      ((inv g x hx).2.symm.trans ((congrArg (a g) h).trans (inv g y hy).2))
    apply s.unique g hg k hk _ (inv g x hx).1 _ (inv g y hy).1 hne
    · exact ex.symm ▸ (inv k x hxk).1
    · exact ey.symm ▸ (inv k y hyk).1
    · rw [(inv g x hx).2, ex, (inv k x hxk).2]
    · rw [(inv g y hy).2, ey, (inv k y hyk).2]

theorem Paired.card (h : Paired G S T a b) {g : γ} (hg : g ∈ G) :
    (S g).card = (T g).card :=
  card_bij' (fun x _ => a g x) (fun y _ => b g y) (h.forward g hg)
    (h.backward g hg) (h.left g hg) (h.right g hg)

theorem Paired.reindex (h : Paired G S T a b) {g : γ} (hg : g ∈ G)
    (e v : ι → ℂ) :
    test (S g) (fun x => conj (e x)) (v ∘ a g) =
      test (T g) (fun y => conj (e (b g y))) v := by
  apply sum_bij' (fun x _ => a g x) (fun y _ => b g y) (h.forward g hg)
    (h.backward g hg) (h.left g hg) (h.right g hg)
  intro x hx
  simp only [Function.comp_apply, h.left g hg x hx]

section Tests

def three (A : Finset ι) (m n v : ι → ℂ) : ℝ :=
  ‖test A (fun _ => 1) v‖ + ‖test A (fun x => conj (m x)) v‖ +
    ‖test A (fun x => conj (n x)) v‖

private theorem one_test {p c H' : ℂ} {H : ℝ} (hp : ‖p‖ ≤ H) (hc : ‖c‖ ≤ H) :
    ‖p * (conj c * H')‖ ≤ H ^ 2 * ‖H'‖ := by
  rw [norm_mul, norm_mul, Complex.norm_conj, ← mul_assoc, sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hp hc (norm_nonneg _) ((norm_nonneg _).trans hp)) (norm_nonneg _)

private theorem three_bound {A : Finset ι} {m n v e : ι → ℂ} {c r f p : ℂ} {H : ℝ}
    (hp : ‖p‖ ≤ H) (hc : ‖c‖ ≤ H) (hr : ‖r‖ ≤ H) (hf : ‖f‖ ≤ H)
    (h : ∀ x ∈ A, e x = c + r * m x + f * n x) :
    ‖p * test A (fun x => conj (e x)) v‖ ≤ H ^ 2 * three A m n v := by
  have he : test A (fun x => conj (e x)) v =
      conj c * test A (fun _ => 1) v +
      conj r * test A (fun x => conj (m x)) v +
      conj f * test A (fun x => conj (n x)) v := by
    simp only [test, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [h x hx, map_add, map_add, map_mul, map_mul]
    ring
  rw [he, mul_add, mul_add, three, mul_add (H ^ 2), mul_add (H ^ 2)]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (one_test hp hc) (one_test hp hr))) (one_test hp hf))

private theorem squares {A : Finset ι} {v w e : ι → ℂ} {p q : ℂ}
    (h : ∀ x ∈ A, e x = p * v x + q * w x) :
    (∑ x ∈ A, ‖e x‖ ^ 2) = (p * test A (fun x => conj (e x)) v +
      q * test A (fun x => conj (e x)) w).re := by
  simp only [test, mul_sum, ← sum_add_distrib, Complex.re_sum]
  refine sum_congr rfl fun x hx => ?_
  have he : p * (conj (e x) * v x) + q * (conj (e x) * w x) = e x * conj (e x) := by
    rw [h x hx]
    ring
  rw [he, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

theorem Paired.six_tests (h : Paired G S T a b) {g : γ} (hg : g ∈ G)
    {m v e : ι → ℂ} {c r f p q : ℂ} {H : ℝ}
    (hc : ‖c‖ ≤ H) (hr : ‖r‖ ≤ H) (hf : ‖f‖ ≤ H) (hp : ‖p‖ ≤ H) (hq : ‖q‖ ≤ H)
    (ha : ∀ x ∈ S g, e x = c + r * m x + f * m (a g x))
    (he : ∀ x ∈ S g, e x = p * v x + q * v (a g x)) :
    (∑ x ∈ S g, ‖e x‖ ^ 2) ≤
      H ^ 2 * three (S g) m (m ∘ a g) v + H ^ 2 * three (T g) m (m ∘ b g) v := by
  have ht (y : ι) (hy : y ∈ T g) :
      e (b g y) = c + f * m y + r * m (b g y) := by
    rw [ha _ (h.backward g hg y hy), h.right g hg y hy]
    ring
  rw [squares (w := v ∘ a g) he, h.reindex hg]
  refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  exact add_le_add (three_bound hp hc hr hf ha) (three_bound hq hc hf hr ht)

private theorem three_total (s : Motions U d G S a)
    (pin : ∀ x ∈ U, Set.InjOn (d x) U) {K : ℝ} (hK : 1 ≤ K)
    (hs : ∀ g ∈ G, K + 1 ≤ ((S g).card : ℝ))
    {R L ε ρ : ℝ} (hu : ∀ i ∈ I, ∀ x ∈ U, ‖u i x‖ ≤ R)
    (hmass : mass U I u ≤ ε * I.card * (U.card : ℝ) ^ 2)
    {m : ι → ℂ} (hL : 1 ≤ L) (hm : ∀ x ∈ U, ‖m x‖ ≤ L)
    (hr : 0 ≤ ρ) (hr' : 2 * L ^ 2 * (R ^ 2 / K + ε) ≤ ρ ^ 2) :
    (∑ g ∈ G, ∑ i ∈ I, ((S g).card : ℝ) * three (S g) m (m ∘ a g) (u i)) ≤
      3 * ρ * I.card * (U.card : ℝ) ^ 3 := by
  have h₁ := s.weighted pin hK hs hu hmass (fun _ _ => 1)
    (fun _ _ _ _ => norm_one.trans_le hL) hr hr'
  have h₂ := s.weighted pin hK hs hu hmass (fun _ x => conj (m x))
    (fun g hg x hx => (Complex.norm_conj _).trans_le (hm _ (s.source g hg hx))) hr hr'
  have h₃ := s.weighted pin hK hs hu hmass (fun g x => conj (m (a g x)))
    (fun g hg x hx => (Complex.norm_conj _).trans_le (hm _ (s.target g hg x hx))) hr hr'
  simp only [three, Function.comp_apply, mul_add, sum_add_distrib]
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)

/-- Finite replacement for the conditional centering step on motions
with at least K+1 matches. The mean function is shared by all columns.
The five coefficients may depend on the motion and the column. -/
theorem Motions.centering (s : Motions U d G S a) (t : Motions U d G T b)
    (pair : Paired G S T a b)
    (pin : ∀ x ∈ U, Set.InjOn (d x) U) {K : ℝ} (hK : 1 ≤ K)
    (hs : ∀ g ∈ G, K + 1 ≤ ((S g).card : ℝ))
    {R L ε ρ H : ℝ} (hu : ∀ i ∈ I, ∀ x ∈ U, ‖u i x‖ ≤ R)
    (hmass : mass U I u ≤ ε * I.card * (U.card : ℝ) ^ 2)
    {m : ι → ℂ} (hL : 1 ≤ L) (hm : ∀ x ∈ U, ‖m x‖ ≤ L)
    (hr : 0 ≤ ρ) (hr' : 2 * L ^ 2 * (R ^ 2 / K + ε) ≤ ρ ^ 2)
    {e : J → γ → ι → ℂ} {c r f p q : J → γ → ℂ}
    (hcoeff : ∀ i ∈ I, ∀ g ∈ G, ‖c i g‖ ≤ H ∧ ‖r i g‖ ≤ H ∧ ‖f i g‖ ≤ H ∧
      ‖p i g‖ ≤ H ∧ ‖q i g‖ ≤ H)
    (ha : ∀ i ∈ I, ∀ g ∈ G, ∀ x ∈ S g, e i g x =
      c i g + r i g * m x + f i g * m (a g x))
    (he : ∀ i ∈ I, ∀ g ∈ G, ∀ x ∈ S g, e i g x =
      p i g * u i x + q i g * u i (a g x)) :
    (∑ g ∈ G, ∑ i ∈ I, ((S g).card : ℝ) * ∑ x ∈ S g, ‖e i g x‖ ^ 2) ≤
      6 * H ^ 2 * ρ * I.card * (U.card : ℝ) ^ 3 := by
  have ht (g : γ) (hg : g ∈ G) : K + 1 ≤ ((T g).card : ℝ) := by
    rw [← pair.card hg]
    exact hs g hg
  have hs' := three_total s pin hK hs hu hmass hL hm hr hr'
  have ht' := three_total t pin hK ht hu hmass hL hm hr hr'
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (add_le_add hs' ht') (sq_nonneg H)).trans_eq
    (by ring))
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun g hg => ?_
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hc, hd, hf, hp, hq⟩ := hcoeff i hi g hg
  have h := pair.six_tests hg (m := m) (v := u i) hc hd hf hp hq (ha i hi g hg) (he i hi g hg)
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq ?_
  rw [pair.card hg]
  ring

end Tests

section Signed

open Derivative

def kernel (x y : Vec) : ℂ := -(x.1 * y.2 + x.2 * y.1)

def Bounded (M : ℝ) (x : Vec) : Prop := ‖x.1‖ ≤ M ∧ ‖x.2‖ ≤ M

/-- The first motion matches x to z and y to w. In the swapped order
only the match from y to z is needed. -/
structure Signed (a b : ℂ) (x y z w : Vec) (δ : ℝ) : Prop where
  normal : ‖a‖ + ‖b‖ = 1
  xz₁ : ‖b * z.1 - a * x.1‖ ≤ δ
  xz₂ : ‖a * z.2 - b * x.2‖ ≤ δ
  yw₁ : ‖b * w.1 - a * y.1‖ ≤ δ
  yw₂ : ‖a * w.2 - b * y.2‖ ≤ δ
  yz₁ : ‖b * z.1 + a * y.1‖ ≤ δ
  yz₂ : ‖a * z.2 + b * y.2‖ ≤ δ

variable {x y z w : Vec} {a' b' : ℂ} {δ M η : ℝ}

private theorem antipodal_aux {a c x y : ℂ}
    (hx : ‖c - a * x‖ ≤ δ) (hy : ‖c + a * y‖ ≤ δ) :
    ‖a‖ * ‖x + y‖ ≤ 2 * δ := by
  rw [← norm_mul, show a * (x + y) = (c + a * y) - (c - a * x) by ring]
  exact (norm_sub_le _ _).trans ((add_le_add hy hx).trans_eq (two_mul _).symm)

theorem Signed.antipodal (h : Signed a' b' x y z w δ) :
    ‖a'‖ * ‖x.1 + y.1‖ ≤ 2 * δ ∧ ‖b'‖ * ‖x.2 + y.2‖ ≤ 2 * δ :=
  ⟨antipodal_aux h.xz₁ h.yz₁, antipodal_aux h.xz₂ h.yz₂⟩

private theorem small_component {a b x z : ℂ} (h : ‖b * z - a * x‖ ≤ δ)
    (ha : 1 / 2 ≤ ‖a‖) (hz : ‖z‖ ≤ M) : ‖x‖ ≤ 2 * (δ + ‖b‖ * M) := by
  have he := norm_sub_le (b * z) (b * z - a * x)
  rw [sub_sub_cancel, norm_mul, norm_mul] at he
  linarith only [he, h, mul_le_mul_of_nonneg_right ha (norm_nonneg x),
    mul_le_mul_of_nonneg_left hz (norm_nonneg b)]

private theorem kernel_le (r s : ℝ) (hx : ‖x.1‖ ≤ r) (hx' : ‖x.2‖ ≤ s)
    (hy : ‖y.1‖ ≤ r) (hy' : ‖y.2‖ ≤ s) :
    ‖kernel x y‖ ≤ 2 * r * s := by
  rw [kernel, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact (add_le_add
    (mul_le_mul hx hy' (norm_nonneg _) ((norm_nonneg _).trans hx))
    (mul_le_mul hx' hy (norm_nonneg _) ((norm_nonneg _).trans hx'))).trans_eq (by ring)

theorem Signed.small_kernel (h : Signed a' b' x y z w δ)
    (hx : Bounded M x) (hy : Bounded M y) (hz : Bounded M z) (hw : Bounded M w) :
    ‖kernel x y‖ ≤ 4 * M * (δ + min ‖a'‖ ‖b'‖ * M) := by
  rcases le_total ‖a'‖ ‖b'‖ with ha | hb
  · rw [min_eq_left ha]
    have hb' : 1 / 2 ≤ ‖b'‖ := by linarith only [ha, h.normal]
    exact (kernel_le _ _ hx.1 (small_component h.xz₂ hb' hz.2) hy.1
      (small_component h.yw₂ hb' hw.2)).trans_eq (by ring)
  · rw [min_eq_right hb]
    have ha' : 1 / 2 ≤ ‖a'‖ := by linarith only [hb, h.normal]
    exact (kernel_le _ _ (small_component h.xz₁ ha' hz.1) hx.2
      (small_component h.yw₁ ha' hw.1) hy.2).trans_eq (by ring)

theorem Signed.dichotomy (h : Signed a' b' x y z w δ)
    (hx : Bounded M x) (hy : Bounded M y) (hz : Bounded M z) (hw : Bounded M w)
    (hη : 0 < η) :
    ‖kernel x y‖ ≤ 4 * M * (δ + η * M) ∨
      (‖x.1 + y.1‖ ≤ 2 * δ / η ∧ ‖x.2 + y.2‖ ≤ 2 * δ / η) := by
  have hm := (norm_nonneg _).trans hx.1
  rcases le_total (min ‖a'‖ ‖b'‖) η with hsmall | hbig
  · exact Or.inl ((h.small_kernel hx hy hz hw).trans (by gcongr))
  obtain ⟨ha, hb⟩ := le_min_iff.mp hbig
  right
  constructor
  · rw [le_div_iff₀ hη, mul_comm]
    exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans h.antipodal.1
  · rw [le_div_iff₀ hη, mul_comm]
    exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans h.antipodal.2

private theorem deviation (hx : Bounded M x) (y : Vec) :
    ‖kernel x y - 2 * x.1 * x.2‖ ≤
      M * ‖x.2 + y.2‖ + M * ‖x.1 + y.1‖ := by
  rw [show kernel x y - 2 * x.1 * x.2 =
    -(x.1 * (x.2 + y.2) + x.2 * (x.1 + y.1)) by unfold kernel; ring, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hx.1 (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hx.2 (norm_nonneg _))

/-- A bound for the product of the distances to the two possible values.
No division by a motion coefficient or cutoff is needed. -/
theorem Signed.product (h : Signed a' b' x y z w δ)
    (hx : Bounded M x) (hy : Bounded M y) (hz : Bounded M z) (hw : Bounded M w) :
    ‖kernel x y‖ * ‖kernel x y - 2 * x.1 * x.2‖ ≤ 32 * M ^ 3 * δ := by
  let r := min ‖a'‖ ‖b'‖
  let D := ‖kernel x y - 2 * x.1 * x.2‖
  have hm := (norm_nonneg _).trans hx.1
  have hd := (norm_nonneg _).trans h.xz₁
  have hr : 0 ≤ r := le_min (norm_nonneg _) (norm_nonneg _)
  have h₁ : r * ‖x.1 + y.1‖ ≤ 2 * δ :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans h.antipodal.1
  have h₂ : r * ‖x.2 + y.2‖ ≤ 2 * δ :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans h.antipodal.2
  have hD : D ≤ 4 * M ^ 2 := by
    refine (deviation hx y).trans ?_
    have h₁' := (norm_add_le x.1 y.1).trans (add_le_add hx.1 hy.1)
    have h₂' := (norm_add_le x.2 y.2).trans (add_le_add hx.2 hy.2)
    exact (add_le_add (mul_le_mul_of_nonneg_left h₂' hm)
      (mul_le_mul_of_nonneg_left h₁' hm)).trans_eq (by ring)
  have hD' : r * D ≤ 4 * M * δ := by
    refine (mul_le_mul_of_nonneg_left (deviation hx y) hr).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h₁ hm, mul_le_mul_of_nonneg_left h₂ hm]
  calc
    _ ≤ 4 * M * (δ + r * M) * D :=
      mul_le_mul_of_nonneg_right (h.small_kernel hx hy hz hw) (norm_nonneg _)
    _ = 4 * M * δ * D + 4 * M ^ 2 * (r * D) := by ring
    _ ≤ 4 * M * δ * (4 * M ^ 2) + 4 * M ^ 2 * (4 * M * δ) := by gcongr
    _ = _ := by ring

/-- The summable form. The correlation on the right is linear in the
second source slot after conjugation. -/
theorem Signed.square (h : Signed a' b' x y z w δ)
    (hx : Bounded M x) (hy : Bounded M y) (hz : Bounded M z) (hw : Bounded M w) :
    ‖kernel x y‖ ^ 2 ≤ (conj (kernel x y) * (2 * x.1 * x.2)).re + 32 * M ^ 3 * δ := by
  rw [← sub_le_iff_le_add']
  have he : ‖kernel x y‖ ^ 2 = (conj (kernel x y) * kernel x y).re := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [he, ← Complex.sub_re, ← mul_sub]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj]
  exact h.product hx hy hz hw

end Signed
end
end Erdos657.Packing
