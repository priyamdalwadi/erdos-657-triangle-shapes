import GeoTreeData
import IslandForceRank

/-!
# Bounded depth for a family of approximate translations

The partner's parent and the source position determine the predicted
rank of each retained match. The cut radii can differ across branches.
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset Erdos657.Geometry.Grid Erdos657.Geometry.IslandForce
open scoped Classical

variable {ι γ : Type} {P V : Finset ι} {G : Finset γ}
  {S : γ → Finset ι} {a : γ → ι → ι} {C I L B : ℕ} {ε η : ℝ}
  {Z : ι → ℂ} {E : ι → ℝ} {R : ℕ → ι → ℝ} {ω : ℂ}

set_option maxHeartbeats 900000 in
theorem Layout.rank (l : Layout P V Z E R L B ε η)
    (m : Family P G S a) (hn : 0 < P.card) (hc : G.card ≤ C * P.card)
    (many : P.card^2 ≤ I * ∑ g ∈ G, (S g).card)
    (hv : V ⊆ P) (tv : ∀ g ∈ G, ∀ x ∈ S g, a g x ∈ V)
    (he : 0 < ε) (hs : 12*(I:ℝ)*ε ≤ 1)
    (hη : 0 ≤ η) (cap : 2*(I:ℝ)*C*η ≤ 1)
    (unit : ‖ω‖ ≤ 1) (sep : separated P Z ω (distortion B))
    (moves : ∀ g ∈ G, Shadow (S g) (a g) (project ω Z) E) :
    (L:ℝ)*ε^2 ≤ 1024*C*I^2 := by
  let W := project ω Z
  let D (g : γ) := resolved P (S g) (a g) W R L
  have sub (g : γ) (_ : g ∈ G) : D g ⊆ S g := sdiff_subset
  have sc := l.cuts.scalar (distortion_pos _) unit sep
  have h (g : γ) (hg : g ∈ G) : Respect (D g) (a g) W R L :=
    respect_resolved (m.source g hg) (m.target g hg) sc (l.precise sep) (moves g hg)
  have fam := m.restrict sub
  have large := remains m hc many tv sc (terminalDisk P Z R L)
    (l.parents hv unit) hη (by
      intro z hz
      convert l.small sep z hz using 5) cap
  let Q (g : γ) (j : ℕ) (x : ι) := R j (a g x)
  have sm : 6*((2*I:ℕ):ℝ)*ε ≤ 1 := by push_cast; linarith only [hs]
  have test := rank_bound fam hn hc large hv
    (fun g hg x hx => tv g hg x (sub g hg hx))
    (q := label P W R L) (f := fun i => indexAt P W R (i+1)) (L := L)
    (p := fun i g => address (D g) W (Q g) i) (u := fun i g => indexAt (D g) W (Q g) (i+1))
    (fun i _ g _ => address_step _ _ _ _ _) (fun _ hi => sc.label_order hi)
    (fun _ hi g hg => sc.sync (fam.source g hg) (fam.target g hg) (h g hg) hi)
    he sm (fun i hi x hx => sc.target_tie hi (hv hx) (l.drop hv unit sep i hi x hx))
    (fun _ x v => prediction P W x v.1)
    (fun _ hi g hg _ hx => (sc.pull (fam.source g hg) (fam.target g hg) (h g hg)).predict hi hx)
  exact test.trans_eq (by push_cast; ring)

#print axioms Layout.rank
end Erdos657.Geometry.Tree
