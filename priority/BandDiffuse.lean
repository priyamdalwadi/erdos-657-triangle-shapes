import BandExpand
import AdaptiveMajority
import TubeRecenter

/-!
# Exclusion for a horizontally diffuse sample

The three tests are sequential. Each required bound on ball mass
is chosen before the corresponding radius. Thus a diffuse limiting
horizontal distribution supplies all three, regardless of the rate
at which its maximum ball mass decreases.
-/

noncomputable section
namespace Erdos657.Geometry.Bands
open Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {X : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {g : Turn K} {p : Quad K}
  {M C H J D : ℕ} {r d δ B η ε : ℝ}


variable {Z : Plane K → ℂ} {a : Plane K → Plane K}
  {S : Finset (Plane K)} {b c u : ℂ} {x y : Plane K}

variable {U V : Finset (Plane K)} {h τ : ℝ} {I : ℕ}


set_option maxHeartbeats 1400000 in
theorem diffuse_exclusion (C : ℕ) :
    ∃ I : ℕ, ∀ B d : ℝ, 0 < B → 0 < d →
    ∃ L : ℕ, ∀ h : ℝ, 0 < h → 4*h ≤ d →
    ∃ J n : ℕ, ∀ r : ℝ, 0 < r → 4*r ≤ d →
    ∃ δ : ℝ, 0 < δ ∧
    ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec), s.1*s.2 ≠ 0 →
    let X := horizontal σ s t
    let Y := vertical σ s t
    (∀ x ∈ P, ‖X x‖ ≤ B) → Sparse P X d I → Sparse P X h L → Sparse P X r J →
    ¬ Tube.Tube P X Y 1 0 δ := by
  obtain ⟨D,hD,gain⟩ := minimal_gain C
  refine ⟨4+2*D,?_⟩
  intro B d hb hd
  obtain ⟨L,m,enlarge⟩ := expand C D B d hb hd
  refine ⟨L,?_⟩
  intro h hh hs
  obtain ⟨η,τ,he,le,ht,force⟩ := enlarge h hh hs
  obtain ⟨J,n,test⟩ := gain B d η hb hd he le
  obtain ⟨v,hv,move⟩ := recenter D B d τ hD hb hd ht
  refine ⟨J,n+m+1,?_⟩
  intro r hr gap
  obtain ⟨u,hu,small⟩ := test r hr gap
  let δ := min u v
  have pos : 0 < δ := lt_min hu hv
  refine ⟨δ,pos,?_⟩
  intro K P hn hp hc σ s t nz X Y box sp sq sr thin
  have sp' : Sparse P X d 4 := sparse_mono sp (by omega)
  obtain ⟨w,hw,size,c,e,large,few⟩ := small δ pos (min_le_left _ _)
    K P (by omega) hp hc σ s t nz box sp' sr thin
  let S := nearLine P X Y c e (η*w)
  let A := nearLine P X Y c e (w/10)
  let T := P \ A
  have sub : S ⊆ P := filter_subset _ _
  have many : P.card ≤ 2*T.card := by
    have l : P.card ≤ T.card + A.card := card_le_card_sdiff_add_card
    change 2*A.card < P.card at few
    omega
  have strip : Tube.Tube S X Y c e δ := fun x hx =>
    (mem_filter.mp hx).2.trans ((mul_le_of_le_one_left hw.le le).trans size)
  obtain ⟨s',t',nz',eq,tube,k,hk,scale⟩ := move δ pos (min_le_right _ _)
    K P σ s t (by omega) nz box (sparse_mono sp (by omega)) thin S sub large c e strip
  have bad := force K P S T (by omega) hp hc sub sdiff_subset large many σ s' t' nz'
  dsimp only at bad
  rw [eq] at bad
  refine bad box sp' sq tube (k*w) ?_ ?_
  · intro x hx
    rw [scale,mul_left_comm η k w]
    exact mul_le_mul_of_nonneg_left (mem_filter.mp hx).2 hk.le
  intro x hx
  obtain ⟨hx,out⟩ := mem_sdiff.mp hx
  have g : w/10 < ‖Y x-c*X x-e‖ := lt_of_not_ge fun l => out (mem_filter.mpr ⟨hx,l⟩)
  rw [scale,mul_div_assoc]
  exact mul_lt_mul_of_pos_left g hk

#print axioms diffuse_exclusion
end Erdos657.Geometry.Bands
