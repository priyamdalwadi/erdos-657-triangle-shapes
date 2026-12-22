import IslandForceBinPin
import IslandForceBinWeighted

/-!
# One-sided visibility with an entropy budget for hidden children

The cuts are balanced on the target only. Both endpoints of the
order test have to be visible. Hidden children may have arbitrary
directions and are paid for using their individual target populations.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce.Bin
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {C I L : ℕ} {ε : ℝ}
  {α : Type} {q : ℕ → Plane K → α} {F : ℕ → α → ℝ} {bad : ℕ → α → Prop}
  {Z : Plane K → ℝ} {E : Plane K → Plane K → ℝ} {d : K → ℝ}

structure PartialTarget (V : Finset (Plane K)) (q : ℕ → Plane K → α) (F : ℕ → α → ℝ) (bad : ℕ → α → Prop)
    (Z : Plane K → ℝ) (E : Plane K → Plane K → ℝ)
    (A : ℕ → α → Plane K) (r : ℕ → α → ℝ) (L : ℕ) : Prop where
  anchor : ∀ i ≤ L, ∀ y ∈ V, A i (q i y) ∈ V
  pos : ∀ i ≤ L, ∀ y ∈ V, 0 < r i (q i y)
  tight : ∀ i ≤ L, ∀ y ∈ V,
    |Z (A i (q i y)) - Z y| + E (A i (q i y)) y ≤ r i (q i y)
  gap : ∀ i < L, ∀ y ∈ V, ∀ w ∈ V, q i y = q i w →
    ¬bad i (q (i+1) y) → ¬bad i (q (i+1) w) →
    F i (q (i+1) y) < F i (q (i+1) w) →
    E (A i (q i y)) y + E (A i (q i y)) w +
    ((offsets L:ℝ)+1)*(r (i+1) (q (i+1) y) + r (i+1) (q (i+1) w)) < Z y - Z w

variable {A : ℕ → α → Plane K} {r : ℕ → α → ℝ}

theorem PartialTarget.close (h : PartialTarget V q F bad Z E A r L) (s : Sees U V d Z E)
    {x y : Plane K} (hx : x ∈ U) (hy : y ∈ V) {i : ℕ} (hi : i ≤ L) :
    |d (len (x,A i (q i y))) - d (len (x,y))| ≤ r i (q i y) := by
  have a := s x hx _ (h.anchor _ hi _ hy) _ hy
  have b := h.tight i hi y hy
  have c := abs_sub_le (d (len (x,A i (q i y))) - d (len (x,y))) (Z (A i (q i y)) - Z y) 0
  simp only [sub_zero] at c
  linarith only [a,b,c]

theorem PartialTarget.separated (h : PartialTarget V q F bad Z E A r L) (s : Sees U V d Z E) :
    PartialOrderTest U V q F (fun i l x => d (len (x,A i l))) r bad L := by
  intro i hi y hy w hw eq by' bw lt x hx z hz
  have a := h.anchor i hi.le y hy
  have e := h.gap i hi y hy w hw eq by' bw lt
  have b := (abs_le.mp (s x hx _ a y hy)).2
  have c := (abs_le.mp (s z hz _ a w hw)).1
  have u := (abs_le.mp (h.close s hx hy (i := i+1) hi)).1
  have v := (abs_le.mp (h.close s hz hw (i := i+1) hi)).2
  linarith only [e,b,c,u,v]


theorem entropy_bound (hp : Proper P) (hd : (distances P).card ≤ C * P.card)
    (hu : U ⊆ P) (hv : V ⊆ P) (dis : Disjoint U V) (p : Cuts V q F L)
    (s : Sees U V d Z E) (h : PartialTarget V q F bad Z E A r L) :
    (L:ℝ)*U.card*V.card ≤ 8192*C*P.card^2 + 77824*U.card*hiddenEntropy V q bad L := by
  obtain ⟨G,S,a,m,c,size,edges⟩ := length_family hp hd hu hv dis
  refine weighted_measure m hu hv c size p r d _ h.pos ?_ (h.separated s)
  intro g hg x hx
  obtain ⟨u,v,e⟩ := edges g hg x hx
  exact ⟨u,v,fun i hi => by simpa only [e] using h.close s u v hi⟩

open Erdos657.Derivative Erdos657.Core Erdos657.Geometry.Residues Erdos657.Geometry.Tube

variable {u v ω : ℂ} {δ : ℝ} {σ : complexField K →+* ℂ} {s t : Vec}

theorem pinned_entropy (hp : Proper P) (hd : (distances P).card ≤ C * P.card)
    (hu : U ⊆ P) (hv : V ⊆ P) (dis : Disjoint U V) (p : Cuts V q F L)
    (box : ∀ x ∈ U, ‖horizontal σ s t x-u‖ ≤ δ ∧ ‖vertical σ s t x-v‖ ≤ δ)
    (unit : ‖ω‖ ≤ 1)
    (h : PartialTarget V q F bad (pin (horizontal σ s t) (vertical σ s t) u v ω)
      (fun y w => δ * span (horizontal σ s t) (vertical σ s t) y w) A r L) :
    (L:ℝ)*U.card*V.card ≤ 8192*C*P.card^2 + 77824*U.card*hiddenEntropy V q bad L :=
  entropy_bound hp hd hu hv dis p (sees_pin box unit) h

#print axioms pinned_entropy
end Erdos657.Geometry.IslandForce.Bin
