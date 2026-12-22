import GeoTreeRank
import IslandForceRankLength
import TubeChart

/-!
# Visible siblings cannot have arbitrarily many cuts

The matchings are the genuine squared length classes between U and V.
The error budget and the rank estimate are both finite. In particular
the argument does not require an incidence estimate for rich motions.
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset Erdos657.Reduction Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Derivative Erdos657.Shapes Erdos657.Geometry.Tube
open Erdos657.Geometry.IslandForce
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)}
  {X Y F H : Plane K → ℂ} {u v : ℂ} {δ M ε η : ℝ} {C I L B : ℕ}
  {R : ℕ → Plane K → ℝ}

set_option maxHeartbeats 900000 in
theorem visible_depth (hp : Proper P) (hd : (distances P).card ≤ C*P.card) (hn : 0 < P.card)
    (hu : U ⊆ P) (hv : V ⊆ P) (dis : Disjoint U V) (many : P.card^2 ≤ I*(U.card*V.card))
    (he : 0 < ε) (hs : 12*(I:ℝ)*ε ≤ 1) (hη : 0 ≤ η) (cap : 2*(I:ℝ)*C*η ≤ 1)
    (chord : parallel U V X Y u v δ)
    (law : ∀ x ∈ U, ∀ y ∈ V, ∀ z ∈ U, ∀ w ∈ V, len (x,y) = len (z,w) →
      (X y-X x)*(Y y-Y x) = (X w-X z)*(Y w-Y z))
    (pos : 0 ≤ δ) (small : 16*δ ≤ 1) (hm : 0 ≤ M) (fine : 16*δ*M*distortion B ≤ 1)
    (vis : ∀ x ∈ P, ∀ y ∈ P, IslandForce.span F H x y ≤
      M * ‖IslandForce.proj F H u v y-IslandForce.proj F H u v x‖)
    (layout : Layout P V (IslandForce.proj F H u v) (envelope X Y F H u v) R L B ε η) :
    (L:ℝ)*ε^2 ≤ 1024*C*I^2 := by
  obtain ⟨G,S,a,fam,hc,num,mem⟩ := length_family hp hd hu hv dis
  obtain ⟨ω,unit,sep⟩ := exists_projection _ _ layout.count
  rw [num] at many
  refine layout.rank fam hn hc many hv (fun g hg x hx => (mem g hg x hx).2.1)
    he hs hη cap unit sep ?_
  intro g hg
  have sub : S g ⊆ U := fun x hx => (mem g hg x hx).1
  have tgt (x : Plane K) (hx : x ∈ S g) := (mem g hg x hx).2.1
  refine visible_shadow sub tgt hu hv unit ?_ chord (fun _ _ => envelope_error _ _ _ _ _ _ _)
    (envelope_visibility sep vis pos small hm fine)
  intro x hx z hz
  exact law x (sub hx) _ (tgt x hx) z (sub hz) _ (tgt z hz)
    ((mem g hg x hx).2.2.trans (mem g hg z hz).2.2.symm)

set_option maxHeartbeats 900000 in
theorem embedded_depth (hp : Proper P) (hd : (distances P).card ≤ C*P.card) (hn : 0 < P.card)
    (hu : U ⊆ P) (hv : V ⊆ P) (dis : Disjoint U V) (many : P.card^2 ≤ I*(U.card*V.card))
    (he : 0 < ε) (hs : 12*(I:ℝ)*ε ≤ 1) (hη : 0 ≤ η) (cap : 2*(I:ℝ)*C*η ≤ 1)
    (σ : complexField K →+* ℂ) (s t : Vec)
    (chord : parallel U V (horizontal σ s t) (vertical σ s t) u v δ)
    (pos : 0 ≤ δ) (small : 16*δ ≤ 1) (hm : 0 ≤ M) (fine : 16*δ*M*distortion B ≤ 1)
    (vis : ∀ x ∈ P, ∀ y ∈ P, IslandForce.span F H x y ≤
      M * ‖IslandForce.proj F H u v y-IslandForce.proj F H u v x‖)
    (layout : Layout P V (IslandForce.proj F H u v) (envelope (horizontal σ s t) (vertical σ s t) F H u v) R L B ε η) :
    (L:ℝ)*ε^2 ≤ 1024*C*I^2 := by
  refine visible_depth hp hd hn hu hv dis many he hs hη cap chord ?_ pos small hm fine vis layout
  intro x _ y _ z _ w _ eq
  rw [← neg_sub (horizontal σ s t x) (horizontal σ s t y),
    ← neg_sub (vertical σ s t x) (vertical σ s t y),
    ← neg_sub (horizontal σ s t z) (horizontal σ s t w),
    ← neg_sub (vertical σ s t z) (vertical σ s t w),
    neg_mul_neg,neg_mul_neg,embedded_product,embedded_product,eq]

#print axioms embedded_depth
end Erdos657.Geometry.Tree
