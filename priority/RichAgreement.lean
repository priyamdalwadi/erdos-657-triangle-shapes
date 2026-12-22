import RichMatches

/-!
# An edge test for a comparison with two active matches

The diagonal weight D may include an allowance for the error in
factorizing the feature norms. It need not have any particular form.
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {ι J : Type} {I : Finset J} {U : Finset ι}
  {u v : J → ι → ℂ} {R ε c : ℝ}

def discrepancy (I : Finset J) (u v : J → ι → ℂ) (x y z w : ι) :=
  ∑ i ∈ I, ‖tensor (u i) (v i) x y - tensor (u i) (v i) z w‖^2

theorem overlap_id (I : Finset J) (u v : J → ι → ℂ) (x y z w : ι) :
    2 * overlap I u v x y z w = tensorSq I u v x y + tensorSq I u v z w -
      discrepancy I u v x y z w := by
  have h (a b : ℂ) : 2 * (a * conj b).re = ‖a‖^2 + ‖b‖^2 - ‖a-b‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  simp only [overlap,tensorSq,discrepancy,Complex.re_sum,mul_sum,h,sum_add_distrib,sum_sub_distrib]

theorem size_upper (hu : Controlled U I R ε u) (hv : Controlled U I R ε v)
    {x z : ι} (hx : x ∈ U) (hz : z ∈ U) :
    matchSize I u v x z ≤ 4 * R^4 * I.card := by
  have hs (i : J) (hi : i ∈ I) (a : ι) (ha : a ∈ U) : intensity u v i a ≤ 2*R^2 := by
    rw [intensity,two_mul]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hu.1 i hi a ha) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hv.1 i hi a ha) 2)
  have h := sum_le_sum (s := I) fun i hi => mul_le_mul (hs i hi x hx) (hs i hi z hz)
    (show 0 ≤ intensity u v i z by unfold intensity; positivity) (by positivity)
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans_eq (by ring)

theorem size_nonneg (I : Finset J) (u v : J → ι → ℂ) (x z : ι) :
    0 ≤ matchSize I u v x z := by unfold matchSize intensity; positivity

theorem overlap_sq (I : Finset J) (u v : J → ι → ℂ) (x y z w : ι) :
    overlap I u v x y z w ^ 2 ≤ matchSize I u v x z * matchSize I u v y w := by
  let f := feature u v
  let A := blocks I
  let p : Tag ι := (false,x,z)
  let q : Tag ι := (true,y,w)
  have diag (a : Tag ι) :
      matchSize I u v a.2.1 a.2.2 = ∑ i ∈ A, ‖f i a‖^2 := by
    have h (z : ℂ) : (z * conj z).re = ‖z‖^2 := by
      rw [Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
    have H := (feature_diag I u v a).symm
    simp only [gram,Complex.re_sum,h] at H
    exact H
  have h : |overlap I u v x y z w| ≤ ∑ i ∈ A, ‖f i p‖ * ‖f i q‖ := by
    rw [overlap,← feature_mix]
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans ?_
    apply sum_le_sum
    intro i _
    rw [norm_mul,Complex.norm_conj]
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h _).trans ?_
  have cs := sum_mul_sq_le_sq_mul_sq A (fun i => ‖f i p‖) (fun i => ‖f i q‖)
  rw [← diag p,← diag q] at cs
  exact cs


private theorem active_of_overlap {m O T T' : ℝ}
    (hm : 0 < m) (hr : 0 < R) (hc : 0 < c)
    (ho : c*m/2 ≤ O) (hT : 0 ≤ T) (hT' : T' ≤ 4*R^4*m) (cs : O^2 ≤ T*T') :
    4*m * (c/(8*R^2))^2 ≤ T := by
  have h := (pow_le_pow_left₀ (by positivity) ho 2).trans
    (cs.trans (mul_le_mul_of_nonneg_left hT' hT))
  field_simp
  apply le_of_mul_le_mul_right _ hm
  linarith only [h]

private theorem geometric_bound {X Y Z W T T' m : ℝ} (hm : 0 < m)
    (xy : 0 ≤ X*Y) (zw : 0 ≤ Z*W) (t : 0 ≤ T) (t' : 0 ≤ T')
    (h : m*T ≤ X*Z) (h' : m*T' ≤ Y*W) :
    2*m*Real.sqrt (T*T') ≤ X*Y+Z*W := by
  apply le_of_sq_le_sq _ (add_nonneg xy zw)
  rw [mul_pow,Real.sq_sqrt (mul_nonneg t t')]
  have H := mul_le_mul h h' (by positivity) ((mul_nonneg hm.le t).trans h)
  linarith only [H,sq_nonneg (X*Y-Z*W)]


def Strong (I : Finset J) (u v : J → ι → ℂ) (D : ι → ℝ) (c : ℝ) (x y : ι) : Prop :=
  0.45 * (D x * D y) + c * I.card^2 ≤ I.card * tensorSq I u v x y

def RegularMatch (I : Finset J) (u v : J → ι → ℂ) (D : ι → ℝ) (x z : ι) : Prop :=
  I.card * matchSize I u v x z ≤ D x * D z

theorem active_comparison (hr : 0 < R) (hc : 0 < c) (hi : I.Nonempty)
    (hu : Controlled U I R ε u) (hv : Controlled U I R ε v)
    {D : ι → ℝ} (hd : ∀ i ∈ U, 0 ≤ D i)
    {x y z w : ι} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hw : w ∈ U)
    (h : Strong I u v D c x y) (h' : Strong I u v D c z w)
    (a : RegularMatch I u v D x z) (b : RegularMatch I u v D y w)
    (e : discrepancy I u v x y z w ≤ c * I.card) :
    4 * I.card * (c/(8*R^2))^2 ≤ matchSize I u v x z ∧
    4 * I.card * (c/(8*R^2))^2 ≤ matchSize I u v y w ∧
    0.45 * Real.sqrt (matchSize I u v x z * matchSize I u v y w) ≤
      overlap I u v x y z w := by
  have hm : 0 < (I.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hi)
  have A := size_nonneg I u v x z
  have B := size_nonneg I u v y w
  have g := geometric_bound hm (mul_nonneg (hd x hx) (hd y hy)) (mul_nonneg (hd z hz) (hd w hw))
    A B a b
  have key : 0.45 * Real.sqrt (matchSize I u v x z * matchSize I u v y w) +
      c * I.card / 2 ≤ overlap I u v x y z w := by
    unfold Strong at h h'
    apply le_of_mul_le_mul_left _ hm
    linarith only [h,h',g,mul_le_mul_of_nonneg_left e hm.le,
      congrArg (fun a => (I.card : ℝ)*a) (overlap_id I u v x y z w)]
  have ho := (le_add_of_nonneg_left (by positivity)).trans key
  have cs := overlap_sq I u v x y z w
  refine ⟨active_of_overlap hm hr hc ho A (size_upper hu hv hy hw) cs,
    active_of_overlap hm hr hc ho B (size_upper hu hv hx hz) (cs.trans_eq (mul_comm _ _)),?_⟩
  exact (le_add_of_nonneg_right (by positivity)).trans key


theorem sparse_agreement (C H : ℕ) {R c η : ℝ} (hr : 0 < R) (hc : 0 < c) (he : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
      n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
      ∀ (ι : Type) (U : Finset ι) (a : ι → Plane K), U.card ≤ P.card →
      (∀ x ∈ U, a x ∈ P) → ∀ (J : Type) (I : Finset J), I.Nonempty →
      ∀ u v : J → ι → ℂ, Controlled U I R ε u → Controlled U I R ε v →
      ∀ D : ι → ℝ, (∀ x ∈ U, 0 ≤ D x) →
      ∀ S ⊆ cycles P P, (∀ p ∈ S, p.1.1 ≠ p.1.2) → Multiplicity S H →
      (∀ p ∈ S, ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, ∃ w ∈ U,
        (a x,a z) = leftPair p ∧ (a y,a w) = rightPair p ∧
        Strong I u v D c x y ∧ Strong I u v D c z w ∧
        RegularMatch I u v D x z ∧ RegularMatch I u v D y w ∧
        discrepancy I u v x y z w ≤ c * I.card) → (S.card : ℝ) ≤ η * P.card^3 := by
  obtain ⟨δ,hδ,n,h⟩ := sparse_tensor C H hr (show 0 < c/(8*R^2) by positivity) he
  refine ⟨δ,hδ,n,?_⟩
  intro K P hn hp hd ι U a size ha J I hi u v hu hv D hD S hs ne mult good
  refine h K P hn hp hd ι U a size ha J I hi u v hu hv S hs ne mult ?_
  intro p h'
  obtain ⟨x,hx,y,hy,z,hz,w,hw,ex,ey,g,g',m,m',e⟩ := good p h'
  exact ⟨x,hx,y,hy,z,hz,w,hw,ex,ey,active_comparison hr hc hi hu hv hD hx hy hz hw g g' m m' e⟩

#print axioms sparse_agreement

end Erdos657.Geometry
