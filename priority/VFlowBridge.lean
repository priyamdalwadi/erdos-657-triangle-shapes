import VFlowRepeat
import VFlowSolve

/-!
# Propagation from the common neighbors of two external pins

No hypothesis on the mutual pin length is needed.
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Heron Polynomial
open scoped Classical

open Core
variable {S : Finset Point} {C m : ℕ} {o e : Point} {s : ℝ}

theorem pin_cost (hp : Reduction.Proper S) (hd : (Shapes.distances S).card ≤ C*S.card)
    (hn : 32*C+2 < S.card)
    (ha : ∀ i ∈ S, 0 < s*d i o) (hb : ∀ i ∈ S, 0 < s*d i e)
    (ia : Set.InjOn (fun i => s*d i o) S) (ib : Set.InjOn (fun i => s*d i e) S)
    (ka : ∀ i ∈ S, SmallValue (s*d i o) m) (kb : ∀ i ∈ S, SmallValue (s*d i e) m) :
    SmallValue (s*d e o) (m^4 * m^4 * 8) := by
  obtain ⟨x,hx,y,hy,z,hz,w,hw,eq,ac,ad,neq⟩ := repeated_quartics hp hd hn ha hb ia ib
  apply eliminate_small (ka _ hx) (kb _ hx) (ka _ hy) (kb _ hy)
    (ka _ hz) (kb _ hz) (ka _ hw) (kb _ hw)
  · obtain ⟨r,hr,miss⟩ := distinct_root (ha _ hx) (hb _ hx) ac ad
    intro zero
    exact neq (quart_of_zero hr miss (ha _ hx).ne' (hb _ hx).ne' zero)
  apply elim_root (chord_eq x y o e s)
  rw [eq]
  exact chord_eq z w o e s

def edgeCost (m : ℕ) := m^4 * (m^4 * m^4 * 8) * 2

theorem all_edges (hp : Reduction.Proper S) (hd : (Shapes.distances S).card ≤ C*S.card)
    (hn : 32*C+2 < S.card)
    (ha : ∀ i ∈ S, 0 < s*d i o) (hb : ∀ i ∈ S, 0 < s*d i e)
    (ia : Set.InjOn (fun i => s*d i o) S) (ib : Set.InjOn (fun i => s*d i e) S)
    (ka : ∀ i ∈ S, SmallValue (s*d i o) m) (kb : ∀ i ∈ S, SmallValue (s*d i e) m)
    (nz : s*d e o ≠ 0) :
    ∀ i ∈ S, ∀ j ∈ S, SmallValue (s*d i j) (edgeCost m) := by
  have t := pin_cost hp hd hn ha hb ia ib ka kb
  intro i hi j hj
  exact side_small (ka i hi) (kb i hi) (ka j hj) (kb j hj) t nz (chord_eq i j o e s)

#print axioms all_edges
end Erdos657.Velocity.Flux
