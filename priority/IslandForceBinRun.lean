import IslandForceBinNode

/-!
# Candidate paths allowing exceptional directions

The candidate sets on different paths may overlap. At a fixed parent
only the visible children are required to have ordered candidate sets.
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

structure Cuts (V : Finset ι) (q : ℕ → ι → α) (F : ℕ → α → ℝ) (L : ℕ) : Prop where
  plan : Plan V V q (fun i => F i ∘ q (i+1)) L
  drop : ∀ i < L, ∀ y ∈ V,
    2 * (cell V (q (i+1)) (q (i+1) y)).card ≤ (cell V (q i) (q i y)).card

structure Run (U V T : Finset ι) (A : ι → ι) (q : ℕ → ι → α) (F : ℕ → α → ℝ)
    (B : ℕ → α → ι → ℤ) (D : ℕ → α → γ → ℤ) (v : ℕ → α → ι → ℝ)
    (bad : ℕ → α → Prop) (L : ℕ) (g : γ) : Prop where
  hit : ∀ x ∈ T, A x ∈ V ∧ Pre U q B D L g (A x) x
  visible : ∀ i < L, ∀ y ∈ V, ∀ w ∈ V, q i y = q i w →
    ¬bad i (q (i+1) y) → ¬bad i (q (i+1) w) →
    F i (q (i+1) y) < F i (q (i+1) w) → ∀ x z,
    Pre U q B D (i+1) g y x → Pre U q B D (i+1) g w z →
    v i (q i y) x < v i (q i y) z

def pool (U : Finset ι) (q : ℕ → ι → α) (B : ℕ → α → ι → ℤ)
    (D : ℕ → α → γ → ℤ) (g : γ) (i : ℕ) (y : ι) :=
  U.filter (Pre U q B D i g y)

def nextPool (U : Finset ι) (q : ℕ → ι → α) (B : ℕ → α → ι → ℤ)
    (D : ℕ → α → γ → ℤ) (g : γ) (i : ℕ) (y : ι) (j : α) :=
  (pool U q B D g i y).filter fun z => B (i+1) j z = D (i+1) j g

theorem mem_pool : x ∈ pool U q B D g i y ↔ Pre U q B D i g y x :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.1,h⟩⟩

theorem Cuts.pool_eq (h : Cuts V q F L) (hi : i ≤ L) (hy : y ∈ V) (hw : w ∈ V)
    (e : q i y = q i w) :
    pool U q B D g i y = pool U q B D g i w := by
  ext z
  rw [mem_pool,mem_pool]
  exact ⟨fun b => b.change h.plan hy hw hi e,fun b => b.change h.plan hw hy hi e.symm⟩

theorem Cuts.next_eq (h : Cuts V q F L) (hi : i < L) (hy : y ∈ V) (hw : w ∈ V)
    (e : q i y = q i w) :
    nextPool U q B D g i y (q (i+1) w) = pool U q B D g (i+1) w := by
  unfold nextPool
  rw [h.pool_eq hi.le hy hw e]
  ext z
  rw [mem_filter,mem_pool,mem_pool]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a.1,?_⟩
    intro j hj
    rcases hj.eq_or_lt with eq|lt
    · rw [eq]; exact b
    exact a.2 _ (Nat.le_of_lt_succ lt)
  exact fun b => ⟨b.down (Nat.le_succ i),b.2 _ le_rfl⟩

theorem cell_inside {T : Finset ι} {p q : ι → α}
    (r : ∀ x ∈ T, ∀ y ∈ T, q x = q y → p x = p y)
    {j : α} (hw : w ∈ T) (e : p w = j) :
    cell (cell T p j) q (q w) = cell T q (q w) := by
  ext x
  simp only [mem_cell]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(r x h.1 w hw h.2).trans e⟩,h.2⟩⟩

theorem Run.split (h : Run U V T A q F B D v bad L g) (p : Cuts V q F L)
    (hi : i < L) (hy : y ∈ V) :
    Split (pool U q B D g i y) (cell V (q i) (q i y)) (cell T (q i ∘ A) (q i y)) A
      (q (i+1)) (nextPool U q B D g i y) (F i) (v i (q i y)) (bad i) := by
  let M := cell T (q i ∘ A) (q i y)
  have witness (j) (hj : j ∈ Matched M A (q (i+1))) :
      ∃ z ∈ V, q i z = q i y ∧ q (i+1) z = j := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact ⟨A x,(h.hit x (mem_cell.mp hx).1).1,(mem_cell.mp hx).2,rfl⟩
  refine ⟨?_,fun _ _ => filter_subset _ _,?_,?_⟩
  · intro x hx
    obtain ⟨hx,e⟩ := mem_cell.mp hx
    obtain ⟨hv,b⟩ := h.hit x hx
    refine ⟨mem_cell.mpr ⟨hv,e⟩,?_⟩
    rw [p.next_eq hi hy hv (Eq.symm e),mem_pool]
    exact b.down hi
  · intro j hj
    obtain ⟨z,hz,e,rfl⟩ := witness j hj
    rw [cell_inside (p.plan.ord _ hi).1 hz e,← e]
    exact p.drop _ hi z hz
  intro j hj k hk ne bj bk le x hx z hz
  obtain ⟨r,hr,a,rfl⟩ := witness j hj
  obtain ⟨s,hs,b,rfl⟩ := witness k hk
  have e := a.trans b.symm
  have lt := lt_of_le_of_ne le (fun l => ne (p.plan.sep _ hi r hr s hs e l))
  rw [p.next_eq hi hy hr a.symm,mem_pool] at hx
  rw [p.next_eq hi hy hs b.symm,mem_pool] at hz
  rw [← a]
  exact h.visible i hi r hr s hs e bj bk lt x z hx hz

#print axioms Run.split
end Erdos657.Geometry.IslandForce.Bin
