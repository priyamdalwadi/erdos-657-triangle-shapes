import ShellCover

/-! # Passing from an overlapping cover to separated disks -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o x y z : Plane K}
  {M N I C H J D : ℕ} {r d δ B η ε : ℝ}
  {a b τ : ℝ} {e : Plane K} {n : ℕ}
  {T : Finset (Plane K)} {A : Finset (Plane K × ℝ)} {p q : Plane K × ℝ}


def Clear (X Y : Plane K → ℂ) (U S : Finset (Plane K)) (B : ℝ)
    (A : Finset (Plane K × ℝ)) : Prop :=
  ∀ x ∈ S, ∀ p ∈ A, x ∉ ringSet X Y U B p

theorem clear_gap (h : Clear X Y U S B A) (ss : S ⊆ U) (hy : y ∈ S) (hp : p ∈ A)
    (near : gap X Y y p.1 ≤ B*p.2) : y ∈ inside X Y S p := by
  refine mem_filter.mpr ⟨hy,?_⟩
  by_contra bad
  apply h y hy p hp
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨ss hy,near⟩,fun n => bad (mem_filter.mp n).2⟩

theorem disjoint_cover (h : Clear X Y U S B A) (ss : S ⊆ U)
    (big : 3 ≤ B) (ok : ∀ p ∈ A, piece X Y U H p)
    (cov : ∀ x ∈ S, ∃ p ∈ A, x ∈ inside X Y U p) :
    ∃ F ⊆ A, Set.PairwiseDisjoint (F : Set (Plane K × ℝ)) (inside X Y S) ∧
      ∀ x ∈ S, ∃ p ∈ F, x ∈ inside X Y S p := by
  let E := A.filter fun p => (inside X Y S p).Nonempty
  have sub : E ⊆ A := filter_subset _ _
  obtain ⟨F,fs,dis,meet⟩ := Grid.greedy_disks E (fun p => -p.2) (inside X Y S)
    (fun _ h => (mem_filter.mp h).2)
  refine ⟨F,fs.trans sub,dis,?_⟩
  intro x hx
  obtain ⟨p,hp,hx'⟩ := cov x hx
  have d₁ : gap X Y x p.1 ≤ p.2 := (mem_filter.mp hx').2
  have pe : p ∈ E := mem_filter.mpr ⟨hp,x,mem_filter.mpr ⟨hx,d₁⟩⟩
  obtain ⟨q,hq,hs,y,hy,hy'⟩ := meet p pe
  have le : p.2 ≤ q.2 := neg_le_neg_iff.mp hs
  have qa := sub (fs hq)
  have d₂ : gap X Y y p.1 ≤ p.2 := (mem_filter.mp hy').2
  have d₃ : gap X Y y q.1 ≤ q.2 := (mem_filter.mp hy).2
  rw [gap_comm] at d₂
  refine ⟨q,hq,clear_gap h ss hx qa ?_⟩
  linarith only [gap_triangle X Y x p.1 y,gap_triangle X Y x y q.1,d₁,d₂,d₃,le,
    mul_le_mul_of_nonneg_right big (ok q qa).2.1.le]

theorem outer_gap (h : Clear X Y U S B A) (ss : S ⊆ U) (hy : y ∈ S) (hp : p ∈ A)
    (out : y ∉ inside X Y S p) : B*p.2 < gap X Y y p.1 :=
  lt_of_not_ge fun l => out (clear_gap h ss hy hp l)

#print axioms disjoint_cover
end Erdos657.Geometry.Shells
