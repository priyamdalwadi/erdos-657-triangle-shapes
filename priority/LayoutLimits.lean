import LayoutCells

/-! # Uniform depth and population parameters for visible matches -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o x y z : Plane K}
  {M N I C H J D : ℕ} {r d δ B η ε : ℝ}
  {a b τ : ℝ} {e : Plane K} {n : ℕ}
  {T : Finset (Plane K)} {A : Finset (Plane K × ℝ)} {p q : Plane K × ℝ}
open Erdos657.Geometry.Tree Erdos657.Geometry.IslandForce
variable {U' V' W : Finset (Plane K)}
  {u v : ℂ} {i L k : ℕ} {Q A₀ G : ℝ} {l : ℕ → Plane K → Plane K × ℝ}
  {h q : ℕ → ℕ}
  {label : ℕ → Plane K → Bool × (Plane K × ℝ)} {R : ℕ → Plane K → ℝ}
  {c : Plane K → Plane K} {Z : Plane K → ℂ}


structure Limits (C I k L : ℕ) (ε η : ℝ) : Prop where
  drop : 2 ≤ k
  tie : 2 ≤ ε*k
  mass : 1 ≤ η*k
  pos : 0 < ε
  small : 12*(I:ℝ)*ε ≤ 1
  nn : 0 ≤ η
  cap : 2*(I:ℝ)*C*η ≤ 1
  depth : 1024*(C:ℝ)*I^2 < (L:ℝ)*ε^2

theorem choose_limits (C I : ℕ) : ∃ k L : ℕ, ∃ ε η : ℝ, Limits C I k L ε η := by
  let ε := 1/(12*(I:ℝ)+1)
  let η := 1/(2*(I:ℝ)*C+1)
  have pe : 0 < ε := by unfold ε; positivity
  have ph : 0 < η := by unfold η; positivity
  obtain ⟨L,hl⟩ := exists_nat_gt (1024*(C:ℝ)*I^2 / ε^2)
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε + 1/η + 2)
  have a : 2/ε < k := by linarith [one_div_pos.mpr ph]
  have b : 1/η < k := by linarith [show 0 < 2/ε by positivity]
  refine ⟨k,L,ε,η,?_,?_,?_,pe,?_,ph.le,?_,(div_lt_iff₀ (by positivity)).mp hl⟩
  · have : (2:ℝ) ≤ k := by linarith [one_div_pos.mpr ph,show 0 < 2/ε by positivity]
    exact_mod_cast this
  · rw [mul_comm]
    exact ((div_lt_iff₀ pe).mp a).le
  · rw [mul_comm]
    exact ((div_lt_iff₀ ph).mp b).le
  · unfold ε
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  unfold η
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

theorem population {U' : Finset (Plane K)} (hm : P.card ≤ I*U.card)
    (survive : U.card ≤ 2*U'.card) : P.card ≤ (I*2)*U'.card := by
  rw [mul_assoc]
  exact hm.trans (Nat.mul_le_mul_left _ survive)

theorem paired_mass (hu : U' ⊆ P) (hv : V' ⊆ P)
    (hm : P.card ≤ I*U'.card) (hn : P.card ≤ I*V'.card) :
    (U' ∪ V').card^2 ≤ I^2 * (U'.card*V'.card) := by
  have le := card_le_card (union_subset hu hv)
  rw [sq,sq,mul_mul_mul_comm I I]
  exact Nat.mul_le_mul (le.trans hm) (le.trans hn)

#print axioms choose_limits
end Erdos657.Geometry.Shells
