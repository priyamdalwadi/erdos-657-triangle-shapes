import AdaptiveLabels

/-!
# Horizontal partitions adapted to a population budget

The number of cells is uniform in the coordinates and in the absolute
scale. On a smaller disk the number of cell labels is bounded by an
absolute constant independent even of the prescribed population and
the enlargement factor.
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P A D : Finset (Plane K)} {X : Plane K → ℂ}
  {m k C N J : ℕ} {r η L : ℝ} {R : Plane K → ℝ} {x y : Plane K}

def Local (P : Finset (Plane K)) (X : Plane K → ℂ) (q : Plane K → Plane K)
    (N : ℕ) (L : ℝ) : Prop :=
  ∀ i ∈ P, ∀ j ∈ P, q i = q j →
    N * (popBall P X i (2*L*‖X j-X i‖)).card ≤ P.card

def Stable (P : Finset (Plane K)) (X : Plane K → ℂ) (q : Plane K → Plane K)
    (δ : ℝ) (B : ℕ) : Prop :=
  ∀ i ∈ P, ((popBall P X i δ).image q).card ≤ B

theorem adaptive_stable {B₀ : ℕ} (pack : PackingLimit 1 B₀)
    (C N : ℕ) (L : ℝ) (hl : 0 < L) :
    ∃ B J n₀ : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ K : Subfield ℝ, ∀ P : Finset (Plane K), n₀ ≤ P.card → Proper P →
    (distances P).card ≤ C*P.card → ∀ X : Plane K → ℂ, ∀ r : ℝ, 0 < r →
    Sparse P X r J → ApproxSquare P X r →
    ∃ q : Plane K → Plane K, (P.image q).card ≤ B ∧
      Local P X q N L ∧ Stable P X q (η*r) B₀ := by
  let η := (32*(L+1))⁻¹
  have hη : 0 < η := by unfold η; positivity
  have small : η ≤ 1/8 := by
    unfold η
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have fine : 16*L*η < 1 := by
    unfold η
    rw [← div_eq_mul_inv,div_lt_one (by positivity)]
    linarith
  obtain ⟨B,packing⟩ := packing_limit hη
  let k := N + 2
  have hk : 0 < k := by unfold k; omega
  refine ⟨k*(k*((C+1)*B)),k,k,η,hη,?_⟩
  intro K P hn hp hd X r hr sp ap
  let m := P.card / k + 1
  have size : P.card < k*m := by
    have a := Nat.mod_add_div P.card k
    have b := Nat.mod_lt P.card hk
    rw [show m = P.card / k + 1 from rfl,mul_add,mul_one]
    omega
  have count : m ≤ P.card := by
    have e := Nat.mul_div_le P.card k
    have f : 2 * (P.card/k) ≤ P.card :=
      (Nat.mul_le_mul_right _ (show 2 ≤ k by unfold k; omega)).trans e
    unfold m
    omega
  obtain ⟨R,h⟩ := radii_exist hr sp count size
  obtain ⟨q,net⟩ := relative_net h hη
  refine ⟨q,net_bound h net ap packing hp hd size.le (Nat.succ_pos _),?_,?_⟩
  · intro i hi j hj same
    have e := net.locality h hη small hl fine hi hj same
    exact (Nat.mul_le_mul (show N ≤ k by unfold k; omega)
      (show (popBall P X i (2*L*‖X j-X i‖)).card ≤ P.card / k from Nat.le_of_lt_succ e)).trans
        (Nat.mul_div_le _ _)
  intro i hi
  have sub : popBall P X i (η*r) ⊆ popBall P X i (η*R i) := by
    intro y hy
    obtain ⟨hy,a⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,a.trans (mul_le_mul_of_nonneg_left
      (by linarith only [h.floor i hi,hr]) hη.le)⟩
  exact (card_le_card (image_mono q sub)).trans (net.stable h hη small pack hi)

theorem adaptive_cover (C N : ℕ) (L : ℝ) (hl : 0 < L) :
    ∃ B J n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ X : Plane K → ℂ, ∀ r : ℝ, 0 < r → Sparse P X r J → ApproxSquare P X r →
    ∃ q : Plane K → Plane K, (P.image q).card ≤ B ∧
      ∀ i ∈ P, ∀ j ∈ P, q i = q j →
        N * (popBall P X i (2*L*‖X j-X i‖)).card ≤ P.card := by
  obtain ⟨_,pack⟩ := packing_limit (show (0:ℝ) < 1 by norm_num)
  obtain ⟨B,J,n,_,_,h⟩ := adaptive_stable pack C N L hl
  refine ⟨B,J,n,?_⟩
  intro K P hn hp hd X r hr sp ap
  obtain ⟨q,b,a,_⟩ := h K P hn hp hd X r hr sp ap
  exact ⟨q,b,a⟩

#print axioms adaptive_stable
#print axioms adaptive_cover

end Erdos657.Geometry.Grid
