import IslandForceBinMeasure
import IslandForceRankLength

/-!
# A one-sided test for true lengths

The target hierarchy is ordered by decreasing scalar position.
A source only has to see the increments of that scalar up to the
prescribed pairwise error. No splitting or ordering of sources is assumed.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce.Bin
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {C I L : ℕ} {ε : ℝ}
  {α : Type} {q : ℕ → Plane K → α} {f : ℕ → Plane K → ℝ}
  {Z : Plane K → ℝ} {E : Plane K → Plane K → ℝ} {d : K → ℝ}

def Sees (U V : Finset (Plane K)) (d : K → ℝ) (Z : Plane K → ℝ)
    (E : Plane K → Plane K → ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ V, ∀ w ∈ V,
    |d (len (x,y)) - d (len (x,w)) - (Z y - Z w)| ≤ E y w

structure Target (V : Finset (Plane K)) (q : ℕ → Plane K → α) (f : ℕ → Plane K → ℝ)
    (Z : Plane K → ℝ) (E : Plane K → Plane K → ℝ)
    (A : ℕ → α → Plane K) (r : ℕ → α → ℝ) (L : ℕ) : Prop where
  anchor : ∀ i ≤ L, ∀ y ∈ V, A i (q i y) ∈ V
  pos : ∀ i ≤ L, ∀ y ∈ V, 0 < r i (q i y)
  tight : ∀ i ≤ L, ∀ y ∈ V,
    |Z (A i (q i y)) - Z y| + E (A i (q i y)) y ≤ r i (q i y)
  gap : ∀ i < L, ∀ y ∈ V, ∀ w ∈ V, q i y = q i w → f i y < f i w →
    E (A i (q i y)) y + E (A i (q i y)) w +
    ((shifts L:ℝ)+1)*(r (i+1) (q (i+1) y) + r (i+1) (q (i+1) w)) < Z y - Z w

variable {A : ℕ → α → Plane K} {r : ℕ → α → ℝ}

theorem Target.close (h : Target V q f Z E A r L) (s : Sees U V d Z E)
    {x y : Plane K} (hx : x ∈ U) (hy : y ∈ V) {i : ℕ} (hi : i ≤ L) :
    |d (len (x,A i (q i y))) - d (len (x,y))| ≤ r i (q i y) := by
  have a := s x hx _ (h.anchor _ hi _ hy) _ hy
  have b := h.tight i hi y hy
  have c := abs_sub_le (d (len (x,A i (q i y))) - d (len (x,y))) (Z (A i (q i y)) - Z y) 0
  simp only [sub_zero] at c
  linarith only [a,b,c]

theorem Target.separated (h : Target V q f Z E A r L) (s : Sees U V d Z E) :
    Separated U V q f (fun i l x => d (len (x,A i l))) r L := by
  intro i hi y hy w hw eq lt x hx z hz
  have a := h.anchor i hi.le y hy
  have e := h.gap i hi y hy w hw eq lt
  have b := (abs_le.mp (s x hx _ a y hy)).2
  have c := (abs_le.mp (s z hz _ a w hw)).1
  have u := (abs_le.mp (h.close s hx hy (i := i+1) hi)).1
  have v := (abs_le.mp (h.close s hz hw (i := i+1) hi)).2
  linarith only [e,b,c,u,v]

theorem target_rank (hp : Proper P) (hd : (distances P).card ≤ C * P.card)
    (hu : U ⊆ P) (dis : Disjoint U V) (hn : 0 < P.card)
    (many : P.card^2 ≤ I * (U.card * V.card))
    (p : Plan P V q f L) (he : 0 < ε) (small : 12*(I:ℝ)*ε ≤ 1)
    (ties : ∀ i < L, ∀ y ∈ V, ((tie P (q i) (f i) y).card:ℝ) ≤
      ε/2 * (cell P (q i) (q i y)).card)
    (s : Sees U V d Z E) (h : Target V q f Z E A r L) :
    (L:ℝ)*ε^2 ≤ 1024*C*I^2 := by
  obtain ⟨G,S,a,m,c,size,edges⟩ := length_family hp hd hu p.sub dis
  rw [size] at many
  refine measure_rank m hn c many p he small ties r d _ h.pos ?_ (h.separated s)
  intro g hg x hx
  obtain ⟨u,v,e⟩ := edges g hg x hx
  exact ⟨u,v,fun i hi => by simpa only [e] using h.close s u v hi⟩

#print axioms target_rank
end Erdos657.Geometry.IslandForce.Bin
