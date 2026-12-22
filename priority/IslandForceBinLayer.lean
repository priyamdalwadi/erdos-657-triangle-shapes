import IslandForceBinRun

/-!
# The entropy inequality on one level of one matching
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

def bank (U V T : Finset ι) (A : ι → ι) (q : ℕ → ι → α)
    (B : ℕ → α → ι → ℤ) (D : ℕ → α → γ → ℤ) (g : γ) (i : ℕ) (x : ι) :=
  localCredit (pool U q B D g i (A x)) (cell V (q i) (q i (A x)))
    (cell T (q i ∘ A) (q i (A x)))

def harm (V : Finset ι) (q : ℕ → ι → α) (bad : ℕ → α → Prop) (i : ℕ) (y : ι) :=
  fee (cell V (q i) (q i y)).card (cell V (q (i+1)) (q (i+1) y)).card (bad i (q (i+1) y))

def gain (U V : Finset ι) (q : ℕ → ι → α) (F : ℕ → α → ℝ)
    (B : ℕ → α → ι → ℤ) (v : ℕ → α → ι → ℝ) (i : ℕ) (x y : ι) : ℝ :=
  cutValue (cell U (prefixTag U q B i y) (prefixTag U q B i y x)) (cell V (q i) (q i y))
    (v i (q i y)) (F i ∘ q (i+1)) x y

theorem sum_partition (T : Finset ι) (q : ι → α) (f h : ι → ℝ)
    (bound : ∀ x ∈ T, ∑ z ∈ cell T q (q x), f z ≤ ∑ z ∈ cell T q (q x), h z) :
    ∑ x ∈ T, f x ≤ ∑ x ∈ T, h x := by
  have maps : Set.MapsTo q (T : Set ι) (T.image q) := fun _ h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to maps,← sum_fiberwise_of_maps_to maps h]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  exact bound x hx

theorem Pre.prefix_pool (b : Pre U q B D i g y x) :
    cell U (prefixTag U q B i y) (prefixTag U q B i y x) = pool U q B D g i y := by
  ext z
  rw [mem_cell,b.prefix_iff,mem_pool]
  exact ⟨And.right,fun a => ⟨a.1,a⟩⟩

set_option maxHeartbeats 750000 in
theorem Run.layer (h : Run U V T A q F B D v bad L g) (p : Cuts V q F L)
    (hi : i < L) :
    (∑ x ∈ T, (bank U V T A q B D g (i+1) x - bank U V T A q B D g i x -
      harm V q bad i (A x) + gain U V q F B v i x (A x)/64)) ≤
      T.card/(32768:ℝ) := by
  have val (E : Finset ι) : ∑ _x ∈ E, (1/32768:ℝ) = E.card/(32768:ℝ) := by
    rw [sum_const,nsmul_eq_mul]; ring
  rw [← val]
  apply sum_partition T (q i ∘ A)
  intro y hy
  have e := (h.split p hi (h.hit y hy).1).node
  rw [val]
  refine le_trans (le_of_eq ?_) e
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hx,eq⟩ := mem_cell.mp hx
  change q i (A x) = q i (A y) at eq
  obtain ⟨hv,pre⟩ := h.hit x hx
  have hw := (h.hit y hy).1
  have refineA : ∀ z ∈ T, ∀ w ∈ T, (q (i+1) ∘ A) z = (q (i+1) ∘ A) w →
      (q i ∘ A) z = (q i ∘ A) w :=
    fun z hz w hw => (p.plan.ord _ hi).1 _ (h.hit z hz).1 _ (h.hit w hw).1
  have ref := cell_inside refineA hx eq
  simp only [Function.comp_apply] at ref
  unfold gain bank harm
  rw [(pre.down hi.le).prefix_pool,p.pool_eq hi.le hv hw eq,
    p.next_eq hi hw hv eq.symm,cell_inside (p.plan.ord _ hi).1 hv eq,
    ref,eq]

#print axioms Run.layer
end Erdos657.Geometry.IslandForce.Bin
