import IslandForceRankFamily
import TubeCount

/-!
# Disjoint graphs indexed by the true length

For each cross edge its squared length records the unique graph
containing the edge. Properness in both directions makes each graph
a partial bijection. There is no need to exclude small graphs.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {C : ℕ}

theorem length_family (hp : Proper P) (hd : (distances P).card ≤ C*P.card)
    (hu : U ⊆ P) (hv : V ⊆ P) (dis : Disjoint U V) :
    ∃ (G : Finset K) (S : K → Finset (Plane K)) (a : K → Plane K → Plane K),
      Family P G S a ∧ G.card ≤ C*P.card ∧ U.card*V.card = ∑ g ∈ G, (S g).card ∧
      ∀ g ∈ G, ∀ x ∈ S g, x ∈ U ∧ a g x ∈ V ∧ len (x,a g x) = g := by
  let G := distances P
  let S (g : K) := U.filter fun x => ∃ y ∈ V, len (x,y) = g
  have witness (g : K) (x) (hx : x ∈ S g) : ∃ y, y ∈ V ∧ len (x,y) = g :=
    (mem_filter.mp hx).2
  choose! a h using witness
  have src (g) (x) (hx : x ∈ S g) : x ∈ U := (mem_filter.mp hx).1
  have sym (x y : Plane K) : lengthLabel y x = len (x,y) := by
    simp only [lengthLabel,len,Heron.sq,Prod.fst_sub,Prod.snd_sub]
    ring
  have m : Family P G S a := by
    refine ⟨fun g _ x hx => hu (src g x hx),fun g _ x hx => hv (h g x hx).1,?_,?_⟩
    · intro g _ x hx z hz eq
      apply proper_label hp _ (hv (h g x hx).1) (hu (src g x hx)) (hu (src g z hz))
      rw [sym,sym,(h g x hx).2,eq,(h g z hz).2]
    intro g _ j _ x hx h' eq
    exact (h g x hx).2.symm.trans ((congrArg (fun y => len (x,y)) eq).trans (h j x h').2)
  refine ⟨G,S,a,m,hd,?_,fun g _ x hx => ⟨src g x hx,h g x hx⟩⟩
  rw [← card_product]
  refine le_antisymm ?_ (m.count _ fun g _ x hx => mem_product.mpr ⟨src g x hx,(h g x hx).1⟩)
  rw [← card_sigma]
  refine le_trans (card_le_card ?_) (card_image_le (f := arc a))
  rintro ⟨x,y⟩ hxy
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  have ne : x ≠ y := fun e => disjoint_left.mp dis hx (e.symm ▸ hy)
  have hg : len (x,y) ∈ G :=
    mem_erase.mpr ⟨gap_nonzero (gap_mem (hu hx) (hv hy) ne),
      mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hv hy,hu hx⟩,rfl⟩⟩
  have hs : x ∈ S (len (x,y)) := mem_filter.mpr ⟨hx,y,hy,rfl⟩
  exact mem_image.mpr ⟨⟨len (x,y),x⟩,mem_sigma.mpr ⟨hg,hs⟩,Prod.ext rfl
    (proper_label hp _ (hu hx) (hv (h _ x hs).1) (hv hy) (h _ x hs).2)⟩

#print axioms length_family
end Erdos657.Geometry.IslandForce
