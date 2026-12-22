import AdaptivePartition

/-!
# Adaptive partition with its radii retained for motion comparisons
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P A D : Finset (Plane K)} {X : Plane K → ℂ}
  {m k C N J : ℕ} {r η L : ℝ} {R : Plane K → ℝ} {x y : Plane K}

theorem adaptive_net (C N : ℕ) (L η : ℝ) (hl : 0 < L) (hη : 0 < η)
    (small : η ≤ 1/32) (fine : 16*L*η < 1) :
    ∃ B : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    N+2 ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ X : Plane K → ℂ, ∀ r : ℝ, 0 < r → Sparse P X r (N+2) → ApproxSquare P X r →
    ∃ R q, Radii P X (P.card/(N+2)+1) r R ∧ Net P X R η q ∧
      (P.image q).card ≤ B ∧ Local P X q N L := by
  obtain ⟨B,packing⟩ := packing_limit hη
  let k := N + 2
  have hk : 0 < k := by unfold k; omega
  refine ⟨k*(k*((C+1)*B)),?_⟩
  intro K P hn hp hd X r hr sp ap
  let m := P.card / k + 1
  have size : P.card < k*m := by
    have a := Nat.mod_add_div P.card k
    have b := Nat.mod_lt P.card hk
    rw [show m = P.card / k + 1 from rfl,mul_add,mul_one]
    omega
  have count : m ≤ P.card := by
    have f : 2 * (P.card/k) ≤ P.card :=
      (Nat.mul_le_mul_right _ (show 2 ≤ k by unfold k; omega)).trans (Nat.mul_div_le _ _)
    unfold m
    omega
  obtain ⟨R,h⟩ := radii_exist hr sp count size
  obtain ⟨q,net⟩ := relative_net h hη
  refine ⟨R,q,h,net,net_bound h net ap packing hp hd size.le (Nat.succ_pos _),?_⟩
  intro i hi j hj same
  have e := net.locality h hη (by linarith) hl fine hi hj same
  exact (Nat.mul_le_mul (show N ≤ k by unfold k; omega)
    (show (popBall P X i (2*L*‖X j-X i‖)).card ≤ P.card / k from Nat.le_of_lt_succ e)).trans
      (Nat.mul_div_le _ _)

#print axioms adaptive_net

end Erdos657.Geometry.Grid
