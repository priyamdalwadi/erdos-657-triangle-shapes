import RichFeatures

/-!
# Real finite samples of normalized complex feature vectors
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {J V : Type} {I : Finset J} {f : J → V → ℂ} {s : V → ℝ}

def signRead (z : ℂ) (b : Bool × Bool) : ℝ :=
  (if b.1 then z.re else -z.re) + (if b.2 then z.im else -z.im)

theorem signRead_bound (z : ℂ) (b : Bool × Bool) : |signRead z b| ≤ 2 * ‖z‖ := by
  refine (abs_add_le _ _).trans ?_
  obtain ⟨a,b⟩ := b
  cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte,abs_neg] <;>
    linarith only [Complex.abs_re_le_norm z,Complex.abs_im_le_norm z]

theorem signRead_sum (z : ℂ) : ∑ b, signRead z b = 0 := by
  rw [Fintype.sum_prod_type]
  simp [signRead]
  ring

theorem signRead_mul (z w : ℂ) :
    ∑ b, signRead z b * signRead w b = 4 * (z * conj w).re := by
  rw [Fintype.sum_prod_type]
  simp [signRead]
  ring

def samples (I : Finset J) := I ×ˢ (univ : Finset (Bool × Bool))

theorem sample_count (I : Finset J) : (samples I).card = I.card * 4 := by
  simp [samples]

def readout (f : J → V → ℂ) (s : V → ℝ) (x : V) (i : J × Bool × Bool) : ℝ :=
  signRead (f i.1 x) i.2 / s x

def corr (I : Finset J) (f : J → V → ℂ) (s : V → ℝ) (x y : V) :=
  (gram I f x y).re / (I.card * (s x * s y))

theorem readout_sum (I : Finset J) (f : J → V → ℂ) (s : V → ℝ) (x : V) :
    ∑ i ∈ samples I, readout f s x i = 0 := by
  simp only [readout,samples,sum_product,← sum_div,signRead_sum,sum_const_zero,zero_div]

theorem readout_mul (I : Finset J) (f : J → V → ℂ) (s : V → ℝ) (x y : V) :
    ∑ i ∈ samples I, readout f s x i * readout f s y i =
      4 * (gram I f x y).re / (s x * s y) := by
  simp only [readout,samples,sum_product,div_mul_div_comm,← sum_div,signRead_mul,
    ← mul_sum,gram,Complex.re_sum]

theorem readout_pair (hi : I.Nonempty) {x y : V}
    (hx : 0 < s x) (hy : 0 < s y)
    (dx : (gram I f x x).re = I.card * s x ^ 2)
    (dy : (gram I f y y).re = I.card * s y ^ 2) :
    Tilt.Pair (samples I) (readout f s x) (readout f s y) (corr I f s x y) := by
  have hc : (I.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr hi)).ne'
  refine ⟨readout_sum _ _ _ _,readout_sum _ _ _ _,?_,?_,?_⟩
  · simp only [sq,readout_mul,sample_count,Nat.cast_mul,Nat.cast_ofNat]
    rw [dx]
    field_simp
  · simp only [sq,readout_mul,sample_count,Nat.cast_mul,Nat.cast_ofNat]
    rw [dy]
    field_simp
  · rw [readout_mul,sample_count,corr,Nat.cast_mul,Nat.cast_ofNat]
    field_simp


def gramEnergy (I : Finset J) (M : Finset V) (f : J → V → ℂ) : ℝ :=
  ∑ x ∈ M, ∑ y ∈ M, ‖gram I f x y‖^2

theorem close_gram {r : ℝ} {M : Finset V} (hr : 0 < r)
    (hi : I.Nonempty) (h : ∀ x ∈ M, r ≤ s x) :
    ((Tilt.closePairs M (corr I f s)).card : ℝ) * (0.01 * I.card * r ^ 2)^2 ≤
      gramEnergy I M f := by
  have lb (p : V × V) (hp : p ∈ Tilt.closePairs M (corr I f s)) :
      (0.01 * I.card * r ^ 2)^2 ≤ ‖gram I f p.1 p.2‖ ^ 2 := by
    obtain ⟨hm,hc⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    have h₁ := h _ hx
    have h₂ := h _ hy
    have h₃ := hr.trans_le h₁
    have h₄ := hr.trans_le h₂
    have h₅ := card_pos.mpr hi
    have hc' := (lt_div_iff₀ (by positivity : 0 < (I.card : ℝ) * (s p.1 * s p.2))).mp hc
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_assoc,sq r]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ hr.le h₃.le) (by positivity))
      (by positivity)).trans (hc'.le.trans (Complex.re_le_norm _))
  rw [← nsmul_eq_mul,← sum_const]
  unfold gramEnergy
  rw [← sum_product']
  exact (sum_le_sum lb).trans (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) fun _ _ _ => sq_nonneg _)

theorem complex_sparse (C H : ℕ) {B r η : ℝ} (hb : 0 < B) (hr : 0 < r) (he : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ,
    ∀ K : Subfield ℝ, ∀ P : Finset (Plane K), n₀ ≤ P.card → Proper P →
    (distances P).card ≤ C * P.card →
    ∀ (V : Type) (M : Finset V) (π : V → PairSite K),
    (∀ v ∈ M, π v ∈ P ×ˢ P) → M.card ≤ 2*P.card^2 →
    ∀ (J : Type) (I : Finset J), I.Nonempty → ∀ (f : J → V → ℂ) (s : V → ℝ),
    (∀ x ∈ M, r ≤ s x) →
    (∀ x ∈ M, (gram I f x x).re = I.card * s x ^ 2) →
    (∀ i ∈ I, ∀ x ∈ M, ‖f i x‖ ≤ B) →
    gramEnergy I M f ≤ ε * I.card^2 * P.card^4 →
    ∀ S ⊆ cycles P P, (∀ p ∈ S, p.1.1 ≠ p.1.2) → Multiplicity S H →
    (∀ p ∈ S, ∃ x ∈ M, ∃ y ∈ M, π x = leftPair p ∧ π y = rightPair p ∧
      0.45 * (I.card * (s x * s y)) ≤ (gram I f x y).re) →
    (S.card : ℝ) ≤ η * P.card^3 := by
  obtain ⟨δ,hδ,n₀,hc⟩ := sparse_correlations C H (2*B/r) η (by positivity) he
  refine ⟨δ * (0.01*r^2)^2,by positivity,n₀,?_⟩
  intro K P hn hp hd V M π sub size J I hi f s hmin diag bound energy S hs ne mult high
  have hi' := card_pos.mpr hi
  refine hc K P hn hp hd V M π sub size (J × Bool × Bool) (samples I)
    (card_pos.mp (by rw [sample_count]; positivity)) (readout f s) (corr I f s)
    (fun x hx y hy => readout_pair hi (hr.trans_le (hmin _ hx)) (hr.trans_le (hmin _ hy))
      (diag x hx) (diag y hy)) ?_ ?_ S hs ne mult ?_
  · intro x hx i h
    have hs' := hr.trans_le (hmin _ hx)
    rw [readout,abs_div,abs_of_pos hs']
    exact div_le_div₀ (by positivity) ((signRead_bound _ _).trans
      (mul_le_mul_of_nonneg_left (bound _ (mem_product.mp h).1 _ hx) (by positivity)))
      hr (hmin _ hx)
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < (0.01 * I.card * r ^ 2 : ℝ)^2)
    exact ((close_gram hr hi hmin).trans energy).trans (le_of_eq (by ring))
  · intro p h
    obtain ⟨x,hx,y,hy,ex,ey,hh⟩ := high p h
    have hx' := hr.trans_le (hmin _ hx)
    have hy' := hr.trans_le (hmin _ hy)
    exact ⟨x,hx,y,hy,ex,ey,(le_div_iff₀ (by positivity)).mpr hh⟩

#print axioms complex_sparse

end Erdos657.Geometry
