import GridJoinedCost
import AdaptivePartition

/-! # A finite sequence of disjoint population bands -/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {X : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {g : Turn K} {p : Quad K}
  {M C H J D : ℕ} {r d δ B η ε : ℝ}



def steps (A : ℕ) (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => steps A b i + 1 + 2*A^2*b (steps A b i)

variable {A : ℕ} {b : ℕ → ℕ}

theorem steps_mono : StrictMono (steps A b) :=
  strictMono_nat_of_lt_succ fun i => by rw [steps]; omega

theorem steps_pos (i : ℕ) : 0 < steps A b i :=
  lt_of_lt_of_le (show 0 < steps A b 0 by simp [steps]) (steps_mono.monotone (Nat.zero_le i))

theorem steps_div {i j n : ℕ} (lt : i < j) :
    n / steps A b j ≤ n / steps A b (i+1) :=
  Nat.div_le_div_left (steps_mono.monotone lt) (steps_pos _)

theorem steps_scale {i k n : ℕ} (bound : k ≤ b (steps A b i)) :
    2*A^2*k*(n / steps A b (i+1)) ≤ n := by
  have sz : 2*A^2*k ≤ steps A b (i+1) := by
    rw [steps]
    exact (Nat.mul_le_mul_left _ bound).trans (Nat.le_add_left _ _)
  exact (Nat.mul_le_mul_right _ sz).trans (Nat.mul_div_le _ _)

theorem combined {W : ℕ} (q : Fin (2*A) → Plane K → Plane K)
    (bound : ∀ i, (P.image (q i)).card ≤ W) :
    (P.image (fun x i => q i x)).card ≤ W^(2*A) := by
  have sub : P.image (fun x i => q i x) ⊆ Fintype.piFinset (fun i => P.image (q i)) := by
    intro f hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
    exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ hx
  refine (card_le_card sub).trans ?_
  rw [Fintype.card_piFinset]
  exact (Finset.prod_le_prod (s := univ) (fun i _ => bound i)).trans_eq
    (by simp)

#print axioms combined
end Erdos657.Geometry.Grid
