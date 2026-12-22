import GridJoinedBands

/-!
# Simultaneous horizontal partitions

The partitions are chosen before the vertical coordinate. The bound on
the number of labels in a small disk is independent of all parameters.
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {X : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {g : Turn K} {p : Quad K}
  {M C H J D : ℕ} {r d δ B η ε : ℝ}



theorem stable_shrink {q : Plane K → Plane K} {u v : ℝ} {R : ℕ}
    (h : Stable P X q v R) (le : u ≤ v) : Stable P X q u R := by
  intro x hx
  refine (card_le_card (image_mono q ?_)).trans (h x hx)
  intro y hy
  obtain ⟨hy,a⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,a.trans le⟩

set_option maxHeartbeats 950000 in
theorem family {R : ℕ} (pack : PackingLimit 1 R) (C A : ℕ) (ha : 0 < A)
    (L : ℝ) (hl : 0 < L) :
    ∃ H J n : ℕ, ∃ ρ : ℝ, 0 < H ∧ 0 < ρ ∧
    ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ X : Plane K → ℂ, ∀ r : ℝ, 0 < r → Sparse P X r J → ApproxSquare P X r →
    ∃ (q : Fin (2*A) → Plane K → Plane K) (lo top : Fin (2*A) → ℕ),
      System P X L A H q lo top ∧ ∀ i, Stable P X (q i) (ρ*r) R := by
  choose b j n u hu cov using fun k => adaptive_stable pack C k L hl
  let a (i : Fin (2*A)) := steps A b i.val
  let W := univ.sup fun i => b (a i)
  let H := A*W + W^(2*A) + 1
  let J := univ.sup fun i => j (a i)
  let N := univ.sup fun i => n (a i)
  have ne : (univ : Finset (Fin (2*A))).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨i₀,_,low⟩ := exists_min_image univ (fun i => u (a i)) ne
  refine ⟨H,J,N,u (a i₀),Nat.succ_pos _,hu _,?_⟩
  intro K P hn hp hd X r hr sp ap
  have f (i) := cov (a i) K P
    ((le_sup (f := fun i => n (a i)) (mem_univ i)).trans hn)
    hp hd X r hr (sparse_mono sp (le_sup (f := fun i => j (a i)) (mem_univ i))) ap
  choose q bound loc stab using f
  have width (i) : (P.image (q i)).card ≤ W :=
    (bound i).trans (le_sup (f := fun i => b (a i)) (mem_univ i))
  refine ⟨q,fun i => P.card / steps A b (i.val+1),fun i => P.card / a i,
    ⟨?_,?_,?_,?_,?_⟩,fun i => stable_shrink (stab i)
      (mul_le_mul_of_nonneg_right (low i (mem_univ i)) hr.le)⟩
  · intro i k ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact Or.inr (steps_div h)
    · exact Or.inl (steps_div h)
  · intro i
    exact (Nat.mul_le_mul_left _ (width i)).trans (by unfold H; omega)
  · exact (combined q width).trans (by unfold H; omega)
  · exact fun i => steps_scale (bound i)
  · intro i x hx y hy eq
    apply (Nat.le_div_iff_mul_le (show 0 < a i from steps_pos _)).mpr
    rw [mul_comm]
    exact loc i x hx y hy eq

#print axioms family
end Erdos657.Geometry.Grid
