import RichTensor

/-!
# Small residual Gram masses exclude correlated comparisons

Only comparisons with bounded multiplicity and separated feature
norms are counted. The parameter ε is independent of the number
of columns and of the number of sites.
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {ι J : Type} {K : Subfield ℝ}

def matchSize (I : Finset J) (u v : J → ι → ℂ) (x z : ι) : ℝ :=
  ∑ i ∈ I, intensity u v i x * intensity u v i z

def overlap (I : Finset J) (u v : J → ι → ℂ) (x y z w : ι) : ℝ :=
  (∑ i ∈ I, tensor (u i) (v i) x y * conj (tensor (u i) (v i) z w)).re

def active (U : Finset ι) (I : Finset J) (u v : J → ι → ℂ) (r : ℝ) :=
  (tags U).filter fun p => 4 * I.card * r^2 ≤ matchSize I u v p.2.1 p.2.2

def proj (a : ι → Plane K) (p : Tag ι) := (a p.2.1,a p.2.2)

theorem sparse_tensor (C H : ℕ) {R r η : ℝ} (hr : 0 < R) (hr' : 0 < r) (he : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
      n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
      ∀ (ι : Type) (U : Finset ι) (a : ι → Plane K), U.card ≤ P.card →
      (∀ x ∈ U, a x ∈ P) → ∀ (J : Type) (I : Finset J), I.Nonempty →
      ∀ u v : J → ι → ℂ, Controlled U I R ε u → Controlled U I R ε v →
      ∀ S ⊆ cycles P P, (∀ p ∈ S, p.1.1 ≠ p.1.2) → Multiplicity S H →
      (∀ p ∈ S, ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, ∃ w ∈ U,
        (a x,a z) = leftPair p ∧ (a y,a w) = rightPair p ∧
        4 * I.card * r^2 ≤ matchSize I u v x z ∧
        4 * I.card * r^2 ≤ matchSize I u v y w ∧
        0.45 * Real.sqrt (matchSize I u v x z * matchSize I u v y w) ≤
          overlap I u v x y z w) → (S.card : ℝ) ≤ η * P.card^3 := by
  obtain ⟨δ,hδ,n₀,hc⟩ := complex_sparse C H (B := R^2) (by positivity) hr' he
  let ε := δ / (4 * R^6)
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε,hε,n₀,?_⟩
  intro K P hn hp hd ι U a hcard ha J I hi u v hu hv S hs ne mult high
  let M := active U I u v r
  let A := blocks I
  have hi' := card_pos.mpr hi
  have hA : 0 < A.card := by unfold A; rw [blocks_card]; positivity
  let f := feature u v
  let D (p : Tag ι) := matchSize I u v p.2.1 p.2.2
  let s (p : Tag ι) := Real.sqrt (D p / A.card)
  have hM : M ⊆ tags U := filter_subset _ _
  have scale (p : Tag ι) (h : p ∈ M) : r^2 ≤ D p / A.card := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < A.card),mul_comm]
    unfold A
    rw [blocks_card,Nat.cast_mul,Nat.cast_ofNat]
    exact (mem_filter.mp h).2
  have eq (p : Tag ι) (h : p ∈ M) : (A.card : ℝ) * s p^2 = D p := by
    unfold s
    rw [Real.sq_sqrt ((sq_nonneg r).trans (scale p h))]
    field_simp
  have sub (p) (h : p ∈ M) : proj a p ∈ P ×ˢ P := by
    obtain ⟨hx,hz⟩ := mem_product.mp (mem_product.mp (hM h)).2
    exact mem_product.mpr ⟨ha _ hx,ha _ hz⟩
  have size : M.card ≤ 2 * P.card^2 := by
    refine (card_le_card hM).trans ?_
    simp only [tags,card_product,card_univ,Fintype.card_bool,← sq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard _)
  refine hc K P hn hp hd (Tag ι) M (proj a) sub size (Block × J) A
    (card_pos.mp hA) f s (fun p h => Real.le_sqrt_of_sq_le (scale p h))
    (fun p h => (feature_diag I u v p).trans (eq p h).symm)
    (fun _ h _ hp' => feature_bound hu hv h (mem_product.mp (hM hp')).2) ?_
    S hs ne mult ?_
  · refine (feature_energy hε.le hu hv hM).trans ?_
    have heq : 4 * ε * R ^ 6 = δ := by unfold ε; field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr hcard) _) (by positivity)
  intro p h
  obtain ⟨x,hx,y,hy,z,hz,w,hw,ex,ey,h₁,h₂,h₃⟩ := high p h
  let l : Tag ι := (false,x,z)
  let j : Tag ι := (true,y,w)
  have ml : l ∈ M := mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨hx,hz⟩⟩,h₁⟩
  have mj : j ∈ M := mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨hy,hw⟩⟩,h₂⟩
  refine ⟨l,ml,j,mj,ex,ey,?_⟩
  have hsqrt : Real.sqrt (D l * D j) = (A.card : ℝ) * (s l * s j) := by
    rw [← eq l ml,← eq j mj,show (A.card : ℝ)*s l^2*(A.card*s j^2) =
      ((A.card : ℝ)*(s l*s j))^2 by ring,Real.sqrt_sq (by unfold s; positivity)]
  change 0.45 * Real.sqrt (D l * D j) ≤ overlap I u v x y z w at h₃
  rw [hsqrt] at h₃
  change 0.45 * _ ≤ (gram (blocks I) (feature u v) (false,x,z) (true,y,w)).re
  rw [feature_mix]
  exact h₃

#print axioms sparse_tensor
end Erdos657.Geometry
