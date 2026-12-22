import AdaptiveData
import GridJoinedBands

/-! # Preserving the radii at every population threshold -/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {X : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {g : Turn K} {p : Quad K}
  {M C H J D : ℕ} {r d δ B η ε : ℝ}



set_option maxHeartbeats 1000000 in
theorem net_family (C A T : ℕ) (L θ : ℝ) (hl : 0 < L)
    (ht : 0 < θ) (sm : θ ≤ 1/32) (fine : 16*L*θ < 1) :
    ∃ H J : ℕ, 0 < H ∧
    ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    J ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ X : Plane K → ℂ, ∀ r : ℝ, 0 < r → Sparse P X r J → ApproxSquare P X r →
    ∃ (q : Fin (2*A) → Plane K → Plane K) (lo top : Fin (2*A) → ℕ),
      System P X L A H q lo top ∧ ∀ i, ∃ m R, T*m ≤ P.card ∧
        Radii P X m r R ∧ Net P X R θ (q i) := by
  choose b cov using fun k => adaptive_net C (2*T+k) L θ hl ht sm fine
  let a (i : Fin (2*A)) := steps A b i.val
  let W := univ.sup fun i => b (a i)
  let H := A*W + W^(2*A) + 1
  let J := univ.sup fun i => 2*T+a i+2
  refine ⟨H,J,Nat.succ_pos _,?_⟩
  intro K P hn hp hd X r hr sp ap
  have low (i) : 2*T+a i+2 ≤ J := le_sup (f := fun i => 2*T+a i+2) (mem_univ i)
  have f (i) := cov (a i) K P ((low i).trans hn)
    hp hd X r hr (sparse_mono sp (low i)) ap
  choose R q rad net bound loc using f
  have width (i) : (P.image (q i)).card ≤ W :=
    (bound i).trans (le_sup (f := fun i => b (a i)) (mem_univ i))
  have small (i) : T*(P.card/(2*T+a i+2)+1) ≤ P.card := by
    have h := (Nat.mul_le_mul_right _ (show 2*T ≤ 2*T+a i+2 by omega)).trans
      (Nat.mul_div_le P.card (2*T+a i+2))
    rw [mul_add,mul_one]
    rw [mul_assoc] at h
    have e := (low i).trans hn
    omega
  refine ⟨q,fun i => P.card / steps A b (i.val+1),fun i => P.card / a i,
    ⟨?_,?_,?_,?_,?_⟩,fun i => ⟨_,_,small i,rad i,net i⟩⟩
  · intro i k ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact Or.inr (steps_div h)
    · exact Or.inl (steps_div h)
  · intro i
    exact (Nat.mul_le_mul_left _ (width i)).trans (by unfold H; omega)
  · exact (combined q width).trans (by unfold H; omega)
  · exact fun i => steps_scale (bound i)
  · intro i x hx y hy eq
    apply (Nat.le_div_iff_mul_le (show 0 < a i from steps_pos _)).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans (loc i x hx y hy eq)

#print axioms net_family
end Erdos657.Geometry.Grid
