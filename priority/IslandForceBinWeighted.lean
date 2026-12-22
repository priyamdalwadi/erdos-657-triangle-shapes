import IslandForceBinEntropy
import IslandForceBinSave

/-!
# Entropy bound with hidden directions

Only visible siblings are compared. There is no lower bound on the size
of a child and there is no upper bound on the number of children.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce.Bin
open Finset Erdos657.Packing Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {ι α β γ : Type} {P V U : Finset ι} {G : Finset γ}
  {S : γ → Finset ι} {a : γ → ι → ι} {C I L : ℕ}

variable {T : Finset ι} {A : ι → ι} {i : ℕ} {q : ℕ → ι → α}
  {F : ℕ → α → ℝ} {bad : ℕ → α → Prop} {v : ℕ → α → ι → ℝ}
  {B : ℕ → α → ι → ℤ} {D : ℕ → α → γ → ℤ} {g : γ}
  {x y w z : ι}

def PartialOrderTest (U V : Finset ι) (q : ℕ → ι → α) (F : ℕ → α → ℝ)
    (v : ℕ → α → ι → ℝ) (r : ℕ → α → ℝ) (bad : ℕ → α → Prop) (L : ℕ) : Prop :=
  ∀ i < L, ∀ y ∈ V, ∀ w ∈ V, q i y = q i w →
    ¬bad i (q (i+1) y) → ¬bad i (q (i+1) w) →
    F i (q (i+1) y) < F i (q (i+1) w) → ∀ x ∈ U, ∀ z ∈ U,
      v i (q i y) x - v (i+1) (q (i+1) y) x +
        offsets L * (r (i+1) (q (i+1) y) + r (i+1) (q (i+1) w)) <
      v i (q i y) z - v (i+1) (q (i+1) w) z

set_option maxHeartbeats 920000 in
theorem weighted_measure (m : Family P G S a) (hu : U ⊆ P) (hv : V ⊆ P)
    (hc : G.card ≤ C*P.card) (many : U.card*V.card = ∑ g ∈ G, (S g).card)
    (p : Cuts V q F L) (r : ℕ → α → ℝ) (d : γ → ℝ) (v : ℕ → α → ι → ℝ)
    (hr : ∀ i ≤ L, ∀ y ∈ V, 0 < r i (q i y))
    (edge : ∀ g ∈ G, ∀ x ∈ S g, x ∈ U ∧ a g x ∈ V ∧
      ∀ i ≤ L, |v i (q i (a g x)) x - d g| ≤ r i (q i (a g x)))
    (sep : PartialOrderTest U V q F v r bad L) :
    (L:ℝ)*U.card*V.card ≤ 8192*C*P.card^2 + 77824*U.card*hiddenEntropy V q bad L := by
  let b (j i : ℕ) (l : α) (x : ι) := bucket (offsets L) j (r i l) (v i l x)
  let e (j i : ℕ) (l : α) (g : γ) := bucket (offsets L) j (r i l) (d g)
  let good (j : ℕ) (g : γ) (x : ι) := ∀ i ≤ L, b j i (q i (a g x)) x = e j i (q i (a g x)) g
  obtain ⟨j,w⟩ := save_offset (L := L) G S good (by
    intro g hg x hx
    obtain ⟨_,hv,h⟩ := edge g hg x hx
    refine (many_saved L (fun i => r i (q i (a g x))) (fun i => v i (q i (a g x)) x)
      (d g) (fun i hi => hr i hi _ hv) h).trans_eq ?_
    apply congrArg Finset.card
    congr 1)
  let T (g : γ) := (S g).filter (good j g)
  have mt := m.restrict (D := T) fun g _ => filter_subset _ _
  have e' : 127*(U.card*V.card) ≤ 128 * ∑ g ∈ G, (T g).card := by
    rw [many]
    refine w.trans_eq ?_
    congr 1
    refine sum_congr rfl fun g _ => ?_
    apply congrArg Finset.card
    unfold T
    congr 1
  have run (g) (hg : g ∈ G) : Run U V (T g) (a g) q F (b j) (e j) v bad L g := by
    constructor
    · intro x hx
      obtain ⟨u,w,_⟩ := edge g hg x (mem_filter.mp hx).1
      exact ⟨w,u,(mem_filter.mp hx).2⟩
    intro i hi y hy w hw eq by' bw lt x z hx hz
    have s := sep i hi y hy w hw eq by' bw lt x hx.1 z hz.1
    have a := abs_le.mp (bucket_width (j := j) (offsets_pos L) (hr _ hi y hy)
      (x := v (i+1) (q (i+1) y) x) (y := d g) (hx.2 _ le_rfl))
    have c := abs_le.mp (bucket_width (j := j) (offsets_pos L) (hr _ hi w hw)
      (x := v (i+1) (q (i+1) w) z) (y := d g) (hz.2 _ le_rfl))
    linarith only [s,a.2,c.1]
  have a := account p hu hv mt hc e' run
  linarith only [a,mul_le_mul_of_nonneg_left (p.budget_le bad)
    (Nat.cast_nonneg (α := ℝ) U.card)]

#print axioms weighted_measure
end Erdos657.Geometry.IslandForce.Bin
