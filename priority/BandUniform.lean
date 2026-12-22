import BandCharge
import BandPoint
import AtomScale

/-! # A uniform population bound on the spread of heights -/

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


theorem sparse_apart (sp : Sparse P X r 2) : Apart P X (4*r) 2 := by
  intro x hx
  have e : P ⊆ (P.filter fun y => ‖X y-X x‖ ≤ 4*r) ∪ (P.filter fun y => 4*r ≤ ‖X y-X x‖) := by
    intro y hy
    exact mem_union.mpr ((le_total _ _).imp
      (fun l => mem_filter.mpr ⟨hy,l⟩) (fun l => mem_filter.mpr ⟨hy,l⟩))
  have cost := (card_le_card e).trans (card_union_le _ _)
  have low := sp _ hx
  omega

theorem sparse_subset {A : ℕ} (sub : S ⊆ P) (size : P.card ≤ A*S.card)
    (ha : 0 < A) (sp : Sparse P X r (A*J)) : Sparse S X r J := by
  intro x hx
  apply Nat.le_of_mul_le_mul_left _ ha
  rw [← mul_assoc]
  exact ((Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ sub))).trans
    (sp _ (sub hx))).trans size

set_option maxHeartbeats 750000 in
theorem height_band (C : ℕ) :
    ∃ J n N : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec),
    let X := horizontal σ s t
    let Y := vertical σ s t
    ∀ B r δ : ℝ, 0 < B → 0 < r → (∀ x ∈ P, ‖X x‖ ≤ B) →
    Sparse P X r J → ApproxSquare P X r → Osc P X Y δ →
    ∀ a w : ℂ, ∃ x ∈ P, let Z := fun i => Y i-a*X i-w
    P.card ≤ N * (band P Z (factor B r) ‖Z x‖).card := by
  obtain ⟨j,n,mass⟩ := separated_double C 2 (12^2)
  let D := 16*(2^2*C)*72*3
  refine ⟨j+2*D+2,n+1,2*D,?_⟩
  intro K P hn hp hd σ s t X Y B r δ hb hr box sp sq osc a w
  have pos : 0 < P.card := by omega
  have ap := sparse_apart (sparse_mono sp (show 2 ≤ _ by omega))
  have d : 0 < 4*r := by positivity
  have count := mass K P (by omega) hp hd X r hr (sparse_mono sp (by omega)) sq (4*r) d ap
  let Z := fun i => Y i-a*X i-w
  have h : P.card^2 ≤ D * (tracePairs P X Z B r).card := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [← pow_succ]
    refine count.trans (Nat.mul_le_mul_left _ (anchor_weight.trans
      (charge_all hp hb hr d le_rfl box osc a w)) |>.trans_eq ?_)
    unfold D Z X Y
    ring
  exact find_band pos (sparse_mono sp (by omega)) h

#print axioms height_band
end Erdos657.Geometry.Bands
