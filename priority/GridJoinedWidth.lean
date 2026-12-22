import GridJoinedNet
import GridJoinedCapture
import AdaptiveLaw

/-! # A large patch with controlled heights on a relative net -/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {X : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {g : Turn K} {p : Quad K}
  {M C H J D : ℕ} {r d δ B η ε : ℝ}



set_option maxHeartbeats 1350000 in
theorem net_graph (C M W : ℕ) (B d η θ : ℝ) (hb : 0 < B) (hd : 0 < d) (he : 0 < η)
    (ht : 0 < θ) (sm : θ ≤ 1/32) (fine : 16*((10+10*B/d)/η)*θ < 1) :
    ∃ H J n : ℕ, 0 < H ∧
    ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec), s.1 ≠ 0 →
    let X := horizontal σ s t
    let Y := vertical σ s t
    ∀ r δ : ℝ, 0 < r → 4*r ≤ d → 0 < δ → δ ≤ r → (10*B/d)*δ ≤ r →
    (∀ x ∈ P, ‖X x‖ ≤ B) → Apart P X d M → Sparse P X r J → ApproxSquare P X r →
    Osc P X Y δ →
    ∃ U ⊆ P, ∃ q m R, P.card ≤ (64*(M^2*C)+1)*U.card ∧ W*m ≤ U.card ∧
      (P.image q).card ≤ H ∧ Radii P X m r R ∧ Net P X R θ q ∧
      FiberWidth U (transverse σ s t) q (2*(η*δ)) := by
  let A := 64*(M^2*C)+1
  have ha : 0 < A := Nat.succ_pos _
  let L := (10+10*B/d)/η
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨H,j,hk,part⟩ := net_family C A (A*W) L θ hl ht sm fine
  let D := 2*A^2*H+1
  obtain ⟨k,m,dk,rare⟩ := missed_limit C H D
  obtain ⟨l,v,mass⟩ := separated_double C M (H^2)
  refine ⟨H,j+k+l,j+m+v+1,hk,?_⟩
  intro K P hn hp hd' σ s t nz X Y r δ hr gap pos sh thin box ap sp sq osc
  obtain ⟨q,lo,top,sys,stable⟩ :=
    part K P (by omega) hp hd' X r hr (sparse_mono sp (by omega)) sq
  obtain ⟨i,o,_,many⟩ := capture hp (by omega) ha (by unfold A; omega) hk
    (show 0 < D from Nat.succ_pos _) (Nat.le_succ _) nz pos he hd gap thin sh osc box
    (sparse_mono sp (by omega))
    (rare K P (by omega) hp hd' X r hr (sparse_mono sp (by omega)))
    (mass K P (by omega) hp hd' X r hr (sparse_mono sp (by omega)) sq d hd ap)
    q lo top sys

  let U := patch P (q i) (NearHeight X Y (η*δ)) o
  obtain ⟨m',R,b,rad,net⟩ := stable i
  have h : P.card ≤ A*U.card := by
    rw [one_div,inv_mul_le_iff₀ (by positivity : (0:ℝ) < A)] at many
    exact_mod_cast many
  have size : W*m' ≤ U.card := by
    apply Nat.le_of_mul_le_mul_left _ ha
    rw [← mul_assoc]
    exact b.trans h
  have width := (Nat.le_mul_of_pos_left _ ha).trans (sys.2.1 i)
  refine ⟨U,filter_subset _ _,q i,m',R,h,size,width,rad,net,?_⟩
  intro x hx y hy eq
  have a := (mem_filter.mp hx).2
  have b := (mem_filter.mp hy).2
  rw [eq] at a
  unfold NearHeight at a b
  rw [norm_sub_rev] at b
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add a b).trans_eq (two_mul _).symm)

#print axioms net_graph
end Erdos657.Geometry.Grid
