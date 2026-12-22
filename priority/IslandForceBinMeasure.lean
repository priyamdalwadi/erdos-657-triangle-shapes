import IslandForceBinPredict
import IslandForceBinKeep

/-!
# A rank bound requiring ordered splits on the target only

A pinned measurement on each target cell is allowed an error depending
on the cell. Comparing measurements on consecutive levels tests the
order of children, even for sources without a hierarchy of their own.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce
open Finset Erdos657.Packing Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {ι α β γ : Type} {P V : Finset ι} {G : Finset γ}
  {S : γ → Finset ι} {a : γ → ι → ι} {C I : ℕ} {ε : ℝ}

namespace Bin

variable {U : Finset ι} {L i j : ℕ}
    {q : ℕ → ι → α} {f : ℕ → ι → ℝ}
    {B : ℕ → α → ι → ℤ} {D : ℕ → α → γ → ℤ} {v : ℕ → α → ι → ℝ}
    {x z y w : ι} {g : γ}

def Separated (U V : Finset ι) (q : ℕ → ι → α) (f : ℕ → ι → ℝ)
    (v : ℕ → α → ι → ℝ) (r : ℕ → α → ℝ) (L : ℕ) : Prop :=
  ∀ i < L, ∀ y ∈ V, ∀ w ∈ V, q i y = q i w → f i y < f i w →
    ∀ x ∈ U, ∀ z ∈ U,
      v i (q i y) x - v (i+1) (q (i+1) y) x +
        shifts L * (r (i+1) (q (i+1) y) + r (i+1) (q (i+1) w)) <
      v i (q i y) z - v (i+1) (q (i+1) w) z

set_option maxHeartbeats 850000 in
theorem measure_rank (m : Family P G S a) (hn : 0 < P.card)
    (hc : G.card ≤ C * P.card) (many : P.card^2 ≤ I * ∑ g ∈ G, (S g).card)
    (p : Plan P V q f L) (he : 0 < ε) (small : 12*(I:ℝ)*ε ≤ 1)
    (ties : ∀ i < L, ∀ y ∈ V, ((tie P (q i) (f i) y).card:ℝ) ≤
      ε/2 * (cell P (q i) (q i y)).card)
    (r : ℕ → α → ℝ) (d : γ → ℝ) (v : ℕ → α → ι → ℝ)
    (hr : ∀ i ≤ L, ∀ y ∈ V, 0 < r i (q i y))
    (edge : ∀ g ∈ G, ∀ x ∈ S g, x ∈ U ∧ a g x ∈ V ∧
      ∀ i ≤ L, |v i (q i (a g x)) x - d g| ≤ r i (q i (a g x)))
    (sep : Separated U V q f v r L) :
    (L:ℝ)*ε^2 ≤ 1024*C*I^2 := by
  let b (j i : ℕ) (l : α) (x : ι) := bucket (shifts L) j (r i l) (v i l x)
  let e (j i : ℕ) (l : α) (g : γ) := bucket (shifts L) j (r i l) (d g)
  let good (j : ℕ) (g : γ) (x : ι) := ∀ i ≤ L, b j i (q i (a g x)) x = e j i (q i (a g x)) g
  obtain ⟨j,w⟩ := choose_offset (L := L) G S good (by
    intro g hg x hx
    obtain ⟨_,hv,h⟩ := edge g hg x hx
    refine (many_offsets L (fun i => r i (q i (a g x))) (fun i => v i (q i (a g x)) x)
      (d g) (fun i hi => hr i hi _ hv) h).trans_eq ?_
    apply congrArg Finset.card
    congr 1)
  let T (g : γ) := (S g).filter (good j g)
  have mt := m.restrict (D := T) fun g _ => filter_subset _ _
  have e' : P.card^2 ≤ (2*I) * ∑ g ∈ G, (T g).card := by
    refine many.trans ((Nat.mul_le_mul_left I w).trans_eq ?_)
    rw [mul_comm 2 I,mul_assoc]
    congr 2
    refine sum_congr rfl fun g _ => ?_
    apply congrArg Finset.card
    unfold T
    congr 1
  have sm : 6*((2*I:ℕ):ℝ)*ε ≤ 1 := by push_cast; linarith only [small]
  have tv (g) (hg : g ∈ G) (x) (hx : x ∈ T g) : a g x ∈ V :=
    (edge g hg x (mem_filter.mp hx).1).2.1
  have hit (g) (hg : g ∈ G) (x) (hx : x ∈ T g) : Pre U q (b j) (e j) L g (a g x) x :=
    ⟨(edge g hg x (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
  have strict (g) (_ : g ∈ G) : Strict U V q f (b j) (e j) v L g := by
    intro i hi y hy w hw eq lt x z hx hz
    have s := sep i hi y hy w hw eq lt x hx.1 z hz.1
    have a := abs_le.mp (bucket_width (j := j) (shifts_pos L) (hr _ hi y hy)
      (x := v (i+1) (q (i+1) y) x) (y := d g) (hx.2 _ le_rfl))
    have c := abs_le.mp (bucket_width (j := j) (shifts_pos L) (hr _ hi w hw)
      (x := v (i+1) (q (i+1) w) z) (y := d g) (hz.2 _ le_rfl))
    linarith only [s,a.2,c.1]
  refine (bin_rank mt hn hc e' p tv he sm ties strict hit).trans_eq ?_
  push_cast
  ring

#print axioms measure_rank
end Bin
end Erdos657.Geometry.IslandForce
