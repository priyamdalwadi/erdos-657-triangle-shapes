import TubeChart
import TubeLine
import Erdos657.SmallDifference

/-!
# An exact affine tube cannot capture a positive fraction

The horizontal scalar projection on an exact affine tube is progression-free
by properness. Every squared scalar difference is determined by a distance
label, contradicting the large difference theorem for large samples.
-/

noncomputable section
namespace Erdos657.Geometry.Tube
open Finset Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.SmallDifference
open scoped Classical Pointwise

variable {K : Subfield ℝ} {P U : Finset (Plane K)}

theorem horizontal_injective (σ : complexField K →+* ℂ) (s t : Vec) (hs : s.1*s.2 ≠ 0) :
    Function.Injective (horizontal σ s t) := by
  intro x y e
  unfold horizontal at e
  exact complexCode_injective (σ.injective
    (mul_left_cancel₀ (left_ne_zero_of_mul hs) (add_right_cancel e)))

theorem vertical_injective (σ : complexField K →+* ℂ) (s t : Vec) (hs : s.1*s.2 ≠ 0) :
    Function.Injective (vertical σ s t) := by
  intro x y e
  unfold vertical at e
  have h : mirror x = mirror y := complexCode_injective (σ.injective
    (mul_left_cancel₀ (right_ne_zero_of_mul hs) (add_right_cancel e)))
  simpa [mirror] using congrArg mirror h

private theorem exact_square (σ : complexField K →+* ℂ) (s t : Vec) (hs : s.1*s.2 ≠ 0)
    (hu : 1 < U.card) {a b : ℂ} (line : Tube U (horizontal σ s t) (vertical σ s t) a b 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x ∈ U, ∀ y ∈ U,
      (horizontal σ s t x - horizontal σ s t y)^2 =
        c * σ (complexCode (lengthLabel x y,0)) := by
  have e (x : Plane K) (hx : x ∈ U) : vertical σ s t x = a * horizontal σ s t x + b := by
    have z := norm_eq_zero.mp (le_antisymm (line _ hx) (norm_nonneg _))
    exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp z)
  have ha : a ≠ 0 := by
    intro z
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hu
    apply ne
    apply vertical_injective σ s t hs
    rw [e x hx,e y hy,z,zero_mul,zero_mul]
  refine ⟨s.1*s.2 / a,div_ne_zero hs ha,?_⟩
  intro x hx y hy
  rw [div_mul_eq_mul_div,eq_div_iff ha]
  change _ = s.1*s.2 * σ (complexCode (len (x,y),0))
  rw [← embedded_product,e x hx,e y hy]
  ring

private theorem free_image (hp : Proper P) (sub : U ⊆ P) {X : Plane K → ℂ}
    {σ : complexField K →+* ℂ} {c : ℂ} (hc : c ≠ 0)
    (eq : ∀ x ∈ U, ∀ y ∈ U, (X x-X y)^2 = c * σ (complexCode (lengthLabel x y,0))) :
    Free (U.image X) := by
  intro x hx y hy z hz add
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
  have e : c * σ (complexCode (lengthLabel j i,0)) =
      c * σ (complexCode (lengthLabel j l,0)) := by
    rw [← eq _ hj _ hi,← eq _ hj _ hl,
      show X j-X i = -(X j-X l) by linear_combination -add,neg_sq]
  have h := congrArg Prod.fst (complexCode_injective (σ.injective (mul_left_cancel₀ hc e)))
  have hil := proper_label hp j (sub hj) (sub hi) (sub hl) h
  rw [← hil] at add
  linear_combination add / 2

private theorem few_differences (sub : U ⊆ P) {X : Plane K → ℂ}
    {σ : complexField K →+* ℂ} {c : ℂ}
    (eq : ∀ x ∈ U, ∀ y ∈ U, (X x-X y)^2 = c * σ (complexCode (lengthLabel x y,0))) :
    (U.image X - U.image X).card ≤ 2 * ((distances P).card + 1) := by
  let f (r : K) := c * σ (complexCode (r,0))
  refine (card_le_twice _ ((allLabels P).image f) ?_).trans
    (Nat.mul_le_mul_left _ (card_image_le.trans (card_insert_le _ _)))
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨lengthLabel i j,label_mem (sub hi) (sub hj),(eq _ hi _ hj).symm⟩

theorem no_exact_tube_fraction (C H : ℕ) :
    ∃ n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K), n₀ ≤ P.card →
      Proper P → (distances P).card ≤ C*P.card →
      ∀ (σ : complexField K →+* ℂ) (s t : Vec), s.1*s.2 ≠ 0 →
      ∀ U ⊆ P, P.card ≤ H*U.card →
      ∀ a b : ℂ, ¬ Tube U (horizontal σ s t) (vertical σ s t) a b 0 := by
  obtain ⟨N,hN⟩ := large_difference (K := ℂ) (2 * (C*H + 1))
  refine ⟨H*(N+2)+1,?_⟩
  intro K P hn hp hd σ s t hs U sub mass a b line
  have sz : N+2 < U.card := by
    by_contra! le
    have l := Nat.mul_le_mul_left H le
    omega
  obtain ⟨c,hc,eq⟩ := exact_square σ s t hs (by omega : 1 < U.card) line
  have big := hN _ (by rw [card_image_of_injective _ (horizontal_injective σ s t hs)]; omega)
    (free_image hp sub hc eq)
  rw [card_image_of_injective _ (horizontal_injective σ s t hs)] at big
  have l := big.trans_le (few_differences sub eq)
  have small := hd.trans (Nat.mul_le_mul_left C mass)
  rw [← Nat.mul_assoc] at small
  rw [Nat.mul_assoc,Nat.add_mul,one_mul] at l
  omega

theorem no_exact_tube (C : ℕ) :
    ∃ n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K), n₀ ≤ P.card →
      Proper P → (distances P).card ≤ C*P.card →
      ∀ (σ : complexField K →+* ℂ) (s t : Vec), s.1*s.2 ≠ 0 →
      ∀ U ⊆ P, P.card ≤ 2*U.card →
      ∀ a b : ℂ, ¬ Tube U (horizontal σ s t) (vertical σ s t) a b 0 :=
  no_exact_tube_fraction C 2

#print axioms horizontal_injective
#print axioms no_exact_tube
end Erdos657.Geometry.Tube
