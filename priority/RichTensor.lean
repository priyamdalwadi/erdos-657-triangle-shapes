import RichComplex
import TensorMass
import TensorScale

/-!
# Feature vectors built from the two residual coordinates

The two roles use opposite, conjugate coordinates. Correlation between
different roles measures agreement of the symmetric tensors on the edges.
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Erdos657.Packing
open scoped Classical ComplexConjugate

variable {ι J : Type} {I : Finset J} {U : Finset ι} {u v : J → ι → ℂ} {R ε : ℝ}

abbrev Tag (ι : Type) := Bool × (ι × ι)
abbrev Block := Bool × Bool

def side (u v : J → ι → ℂ) (b a : Bool) (i : J) (x : ι) : ℂ :=
  if b then (if a then conj (u i x) else conj (v i x))
  else (if a then v i x else u i x)

def part (u v : J → ι → ℂ) (b : Bool) (a : Block) (i : J) (p : ι × ι) :=
  side u v b a.1 i p.1 * conj (side u v b a.2 i p.2)

def feature (u v : J → ι → ℂ) (a : Block × J) (p : Tag ι) : ℂ :=
  part u v p.1 a.1 a.2 p.2

def blocks (I : Finset J) := (univ : Finset Block) ×ˢ I

theorem blocks_card (I : Finset J) : (blocks I).card = 4 * I.card := by
  simp [blocks,Block]

theorem feature_mix (I : Finset J) (u v : J → ι → ℂ) (x z y w : ι) :
    gram (blocks I) (feature u v) (false,x,z) (true,y,w) =
      ∑ i ∈ I, tensor (u i) (v i) x y * conj (tensor (u i) (v i) z w) := by
  rw [gram,blocks,sum_product,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  simp [feature,part,side,tensor]
  ring

def intensity (u v : J → ι → ℂ) (i : J) (x : ι) : ℝ := ‖u i x‖^2 + ‖v i x‖^2

theorem feature_diag (I : Finset J) (u v : J → ι → ℂ) (p : Tag ι) :
    (gram (blocks I) (feature u v) p p).re =
      ∑ i ∈ I, intensity u v i p.2.1 * intensity u v i p.2.2 := by
  rw [gram,blocks,sum_product,sum_comm,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  have h (z : ℂ) : (z * conj z).re = ‖z‖^2 := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  simp only [Complex.re_sum,h]
  obtain ⟨b,x,z⟩ := p
  cases b <;> simp [feature,part,side,intensity] <;> ring

def Controlled (U : Finset ι) (I : Finset J) (R ε : ℝ) (u : J → ι → ℂ) : Prop :=
  (∀ i ∈ I, ∀ x ∈ U, ‖u i x‖ ≤ R) ∧ mass U I u ≤ ε * I.card * (U.card : ℝ)^2

theorem Controlled.bar (h : Controlled U I R ε u) :
    Controlled U I R ε (fun i x => conj (u i x)) := by
  refine ⟨fun i hi x hx => ?_,?_⟩
  · rw [Complex.norm_conj]
    exact h.1 i hi x hx
  rw [mass_conjugate]
  exact h.2

theorem side_bound (hu : Controlled U I R ε u) (hv : Controlled U I R ε v)
    (b a : Bool) : Controlled U I R ε (side u v b a) := by
  cases b <;> cases a
  · exact hu
  · exact hv
  · exact hv.bar
  · exact hu.bar

theorem feature_bound (hu : Controlled U I R ε u) (hv : Controlled U I R ε v)
    {i : Block × J} (hi : i ∈ blocks I) {p : Tag ι}
    (hp : p.2 ∈ U ×ˢ U) : ‖feature u v i p‖ ≤ R^2 := by
  obtain ⟨hx,hz⟩ := mem_product.mp hp
  have h := (mem_product.mp hi).2
  rw [feature,part,norm_mul,Complex.norm_conj,sq]
  have a := (side_bound hu hv p.1 i.1.1).1 _ h _ hx
  exact mul_le_mul a ((side_bound hu hv _ _).1 _ h _ hz) (norm_nonneg _) ((norm_nonneg _).trans a)


set_option maxHeartbeats 800000 in
theorem part_bound (he : 0 ≤ ε) (hu : Controlled U I R ε u) (hv : Controlled U I R ε v)
    (b c : Bool) (a : Block) :
    (∑ p ∈ U ×ˢ U, ∑ q ∈ U ×ˢ U, ‖crossGram I (part u v b a) (part u v c a) p q‖^2) ≤
      ε * R^6 * (I.card : ℝ)^2 * ((U ×ˢ U).card : ℝ)^2 :=
  pairColumn_uniform (u := side u v b a.1)
    (v := fun i x => conj (side u v b a.2 i x)) (u' := side u v c a.1)
    (v' := fun i x => conj (side u v c a.2 i x)) he (side_bound hu hv b a.1).1 (side_bound hu hv b a.2).bar.1
    (side_bound hu hv c a.1).1 (side_bound hu hv c a.2).bar.1
    (side_bound hu hv b a.1).2 (side_bound hu hv c a.1).2

private theorem block_sum_sq (f : Block → ℂ) :
    ‖∑ a, f a‖^2 ≤ 4 * ∑ a, ‖f a‖^2 := by
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Block => (1 : ℝ)) (fun a => ‖f a‖)
  simp only [one_mul, one_pow, sum_const,nsmul_eq_mul,mul_one,card_univ] at cs
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa [Block] using cs

theorem row_energy (he : 0 ≤ ε) (hu : Controlled U I R ε u) (hv : Controlled U I R ε v)
    (b c : Bool) :
    (∑ p ∈ U ×ˢ U, ∑ q ∈ U ×ˢ U,
      ‖gram (blocks I) (feature u v) (b,p) (c,q)‖^2) ≤
      16 * (ε * R^6 * (I.card : ℝ)^2 * ((U ×ˢ U).card : ℝ)^2) := by
  let T := U ×ˢ U
  let f (p q : ι × ι) (a : Block) := crossGram I (part u v b a) (part u v c a) p q
  have h (p q : ι × ι) :
      ‖gram (blocks I) (feature u v) (b,p) (c,q)‖^2 ≤ 4 * ∑ a, ‖f p q a‖^2 := by
    rw [gram,blocks,sum_product]
    exact block_sum_sq (f p q)
  have hg := sum_le_sum (s := T) fun p _ => sum_le_sum (s := T) fun q _ => h p q
  simp only [← mul_sum] at hg
  refine hg.trans ?_
  have aux (p : ι × ι) : ∑ q ∈ T, ∑ a, ‖f p q a‖^2 =
      ∑ a, ∑ q ∈ T, ‖f p q a‖^2 := sum_comm
  simp_rw [aux]
  rw [sum_comm]
  have hh := sum_le_sum (s := (univ : Finset Block)) fun a _ => part_bound he hu hv b c a
  rw [sum_const,nsmul_eq_mul,show (univ : Finset Block).card = 4 by decide] at hh
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
  push_cast
  ring

def tags (U : Finset ι) := (univ : Finset Bool) ×ˢ (U ×ˢ U)

theorem feature_energy (he : 0 ≤ ε) (hu : Controlled U I R ε u) (hv : Controlled U I R ε v)
    {M : Finset (Tag ι)} (hm : M ⊆ tags U) :
    gramEnergy (blocks I) M (feature u v) ≤
      4 * ε * R^6 * ((blocks I).card : ℝ)^2 * (U.card : ℝ)^4 := by
  have full : gramEnergy (blocks I) M (feature u v) ≤
      gramEnergy (blocks I) (tags U) (feature u v) := by
    refine (sum_le_sum fun p (_ : p ∈ M) =>
      sum_le_sum_of_subset_of_nonneg (f := fun q => ‖gram (blocks I) (feature u v) p q‖^2)
        hm (fun _ _ _ => by positivity)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ => by positivity)
  refine full.trans ?_
  let T := U ×ˢ U
  let g (x y : Tag ι) := ‖gram (blocks I) (feature u v) x y‖^2
  have aux (b : Bool) : ∑ p ∈ T, ∑ y ∈ tags U, g (b,p) y =
      ∑ c : Bool, ∑ p ∈ T, ∑ q ∈ T, g (b,p) (c,q) := by
    simp only [show tags U = (univ : Finset Bool) ×ˢ T from rfl,sum_product]
    rw [sum_comm]
  change (∑ x ∈ tags U, ∑ y ∈ tags U, g x y) ≤ _
  rw [show tags U = (univ : Finset Bool) ×ˢ T from rfl,sum_product]
  change (∑ b : Bool, ∑ p ∈ T, ∑ y ∈ tags U, g (b,p) y) ≤ _
  simp_rw [aux]
  have h := sum_le_sum (s := (univ : Finset Bool)) fun b _ =>
    sum_le_sum (s := (univ : Finset Bool)) fun c _ => row_energy he hu hv b c
  refine h.trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,blocks_card,card_product,
    Nat.cast_mul,Nat.cast_ofNat]
  ring

#print axioms feature_energy

end Erdos657.Geometry
