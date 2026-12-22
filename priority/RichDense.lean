import RichFailure
import TensorRatio

/-!
# A large residual interaction produces many marked edges
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open scoped Classical

variable {ι J : Type} {U : Finset ι} {I : Finset J} {a b : J → ι → ℂ}
  {K : Subfield ℝ} {X : ι → Plane K} {R η ε : ℝ}

def cutoff (R η : ℝ) := 2 * (2*R)^2 / η
def height (R η : ℝ) := Real.sqrt (cutoff R η) * (2*R)
def fraction (R η : ℝ) := η^2 / (200*(2*R)^4)
def tol (η : ℝ) := 0.005*η^2

theorem Controlled.mono {u : J → ι → ℂ} {δ : ℝ} (h : Controlled U I R ε u) (he : ε ≤ δ) :
    Controlled U I R δ u :=
  ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (Nat.cast_nonneg _)) (sq_nonneg _))⟩

theorem dense_marked (hU : U.Nonempty) (hI : I.Nonempty) (inj : Function.Injective X)
    (hR : 1 ≤ R) (he : 0 < η)
    (ha : ∀ i ∈ I, ∑ x ∈ U, ‖a i x‖ ^ 2 = U.card)
    (hb : ∀ i ∈ I, ∑ x ∈ U, ‖b i x‖ ^ 2 = U.card)
    (hra : ∀ i ∈ I, ∀ x ∈ U, ‖a i x‖ ≤ R)
    (hrb : ∀ i ∈ I, ∀ x ∈ U, ‖b i x‖ ≤ R)
    (hsize : 400*(2*R)^4 ≤ η^2*U.card)
    (err : 16 * R^2 * ε ≤ 0.01 * η^2)
    (ma : mass U I (noise I a) ≤ ε * I.card * (U.card : ℝ)^2)
    (mb : mass U I (noise I b) ≤ ε * I.card * (U.card : ℝ)^2)
    (mix : η * I.card * (U.card : ℝ)^2 ≤ mixed U I a b) :
    ∃ t : ℝ, 0 < t ∧ t ≤ cutoff R η ∧ t⁻¹ ≤ cutoff R η ∧
      let u := stretch t (noise I a)
      let v := stretch t⁻¹ (noise I b)
      let D := adjusted I u v (allowance (height R η) η)
      Controlled U I (height R η) (cutoff R η * ε) u ∧
      Controlled U I (height R η) (cutoff R η * ε) v ∧
      (∀ x ∈ U, 0 ≤ D x) ∧
      ∃ E, Marked U X I u v D (tol η) E ∧ (∀ e ∈ E, e.swap ∈ E) ∧
        fraction R η * (U.card : ℝ)^2 ≤ E.card := by
  have rp : 0 < R := by linarith
  have u : Controlled U I (2*R) ε (noise I a) :=
    ⟨fun i hi x hx => noise_norm rp.le (fun j hj => hra j hj x hx) i hi,ma⟩
  have v : Controlled U I (2*R) ε (noise I b) :=
    ⟨fun i hi x hx => noise_norm rp.le (fun j hj => hrb j hj x hx) i hi,mb⟩
  obtain ⟨t,ht,eq,ht',ht''⟩ := bounded_balance hU hI (by positivity) he u.1 v.1 mix
  have hu := stretch_control ht ht' u
  have hv := stretch_control (inv_pos.mpr ht) ht'' v
  refine ⟨t,ht,ht',ht'',hu,hv,?_,?_⟩
  · intro x _
    have := allowance_pos (height R η) he
    unfold adjusted weight intensity
    positivity
  let d := scaledDiag I (noise I a) (noise I b) t
  have pos (x) (_ : x ∈ U) : 0 ≤ d x := by unfold d scaledDiag; positivity
  have prod := scaledDiag_noise rp ha hb hra hrb ht eq
  have small : 4 * (2 * (I.card : ℝ) * R ^ 2 *
      (mass U I (noise I a) + mass U I (noise I b))) ≤
      0.01 * η^2 * ((I.card : ℝ)*U.card)^2 := by
    have h := mul_le_mul_of_nonneg_left (add_le_add ma mb)
      (by positivity : 0 ≤ 2 * (I.card : ℝ)*R^2)
    linarith only [h,mul_le_mul_of_nonneg_right err (sq_nonneg ((I.card : ℝ)*U.card))]
  have count := tensor_dense hU hI (show 1 ≤ 2*R by linarith) he u.1 v.1 pos hsize small mix prod
  let f (p : ι × ι) := (X p.1,X p.2)
  have hf : Function.Injective f := by
    intro p q h
    exact Prod.ext (inj (congrArg Prod.fst h)) (inj (congrArg Prod.snd h))
  let E := densePairs U I (noise I a) (noise I b) d η
  refine ⟨E.image f,?_,?_,?_⟩
  · intro e h
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hxy).1
    exact ⟨x,hx,y,hy,(mem_filter.mp hxy).2.1,rfl,rfl,strong_of_dense ht he hu hv hxy⟩
  · intro e h
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨(y,x),densePairs_swap hxy,rfl⟩
  rw [card_image_of_injective _ hf]
  exact count

#print axioms dense_marked
end Erdos657.Geometry
