import GridJoinedCapture
import GridJoinedSelect

/-!
# A finite graph estimate for magnified heights

The density loss depends only on the distance and separation counts.
In particular it is independent of the desired precision, of the
amplitude of the magnification, and of the absolute horizontal scale.
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {X : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {g : Turn K} {p : Quad K}
  {M C H J D : ℕ} {r d δ B η ε : ℝ}



def GraphPatch (P : Finset (Plane K)) (X Y : Plane K → ℂ) (N : ℕ) (r ε : ℝ) : Prop :=
  ∃ U ⊆ P, P.card ≤ N*U.card ∧ Modulus U X Y r ε

set_option maxHeartbeats 1200000 in
theorem uniform_graph (C M : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ B d η : ℝ, 0 < B → 0 < d → 0 < η →
    ∃ J n : ℕ, ∃ ρ : ℝ, 0 < ρ ∧
    ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec), s.1 ≠ 0 →
    let X := horizontal σ s t
    let Y := vertical σ s t
    ∀ r δ : ℝ, 0 < r → 4*r ≤ d → 0 < δ → δ ≤ r → (10*B/d)*δ ≤ r →
    (∀ x ∈ P, ‖X x‖ ≤ B) → Apart P X d M → Sparse P X r J → ApproxSquare P X r →
    Osc P X Y δ → GraphPatch P X Y N (ρ*r) (2*(η*δ)) := by
  let A := 64*(M^2*C)+1
  have ha : 0 < A := Nat.succ_pos _
  obtain ⟨R,pack⟩ := packing_limit (show (0:ℝ) < 1 by norm_num)
  refine ⟨A*R^2+1,Nat.succ_pos _,?_⟩
  intro B d η hb hd he
  let L := (10+10*B/d)/η
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨H,j,n,ρ,hk,p,part⟩ := family pack C A ha L hl
  let D := 2*A^2*H+1
  obtain ⟨k,m,dk,rare⟩ := missed_limit C H D
  obtain ⟨l,v,mass⟩ := separated_double C M (H^2)
  refine ⟨j+k+l,n+m+v+1,ρ,p,?_⟩
  intro K P hn hp hd' σ s t nz X Y r δ hr gap pos sh thin box ap sp sq osc
  obtain ⟨q,lo,top,sys,stable⟩ :=
    part K P (by omega) hp hd' X r hr (sparse_mono sp (by omega)) sq
  obtain ⟨i,o,_,many⟩ := capture hp (by omega) ha (by unfold A; omega) hk
    (show 0 < D from Nat.succ_pos _) (Nat.le_succ _) nz pos he hd gap thin sh osc box
    (sparse_mono sp (by omega))
    (rare K P (by omega) hp hd' X r hr (sparse_mono sp (by omega)))
    (mass K P (by omega) hp hd' X r hr (sparse_mono sp (by omega)) sq d hd ap)
    q lo top sys
  obtain ⟨U,sub,large,good⟩ := patch_graph (Y := Y) (ε := η*δ) pack (stable i) (mul_pos p hr) o
  refine ⟨U,sub,?_,good⟩
  have h : P.card ≤ A*(patch P (q i) (NearHeight X Y (η*δ)) o).card := by
    rw [one_div,inv_mul_le_iff₀ (by positivity : (0:ℝ) < A)] at many
    exact_mod_cast many
  refine (h.trans (Nat.mul_le_mul_left _ large)).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

#print axioms uniform_graph
end Erdos657.Geometry.Grid
