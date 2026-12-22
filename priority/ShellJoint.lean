import ShellChunk

/-! # Selecting a single small disk in the product chart -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o x y z : Plane K}
  {M N I C H J D : ℕ} {r d δ B η ε : ℝ}
  {a b τ : ℝ} {e : Plane K} {n : ℕ}


variable {f : ℕ → ℝ}

theorem min_prefix (hf : ∀ i, 0 < f i) (N : ℕ) :
    ∃ u : ℝ, 0 < u ∧ ∀ i ≤ N, u ≤ f i := by
  obtain ⟨i,_,h⟩ := exists_min_image (range (N+1)) f (by simp)
  exact ⟨f i,hf i,fun j hj => h _ (mem_range.mpr (by omega))⟩

theorem max_prefix (g : ℕ → ℕ) (N : ℕ) : ∃ n : ℕ, ∀ i ≤ N, g i ≤ n := by
  obtain ⟨i,_,h⟩ := exists_max_image (range (N+1)) g (by simp)
  exact ⟨g i,fun j hj => h _ (mem_range.mpr (by omega))⟩

theorem joint_chunk (C I : ℕ) (hf : ∀ i, 0 < f i) :
    ∃ N n : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ {K : Subfield ℝ} {P U V : Finset (Plane K)}
      {σ : complexField K →+* ℂ} {s t : Vec} {o e : Plane K} {a b d : ℝ},
      Window C I n η P U V σ s t o e a b d →
      ∃ J ≤ N, ∃ x ∈ U, ∃ S ⊆ U, P.card ≤ J*S.card ∧
        Disk (horizontal σ s t) (vertical σ s t) S x (f J*a) := by
  have ht (j) : 0 < f j/2 := half_pos (hf j)
  choose A m δ hδ vert using fun i => horizontal_chunk C (I+i) (f := f) hf
  choose g hg small using fun i => min_prefix (f := fun j => f j/2) ht (A i)
  obtain ⟨L,n,τ,hτ,hor⟩ := horizontal_chunk C I hg
  obtain ⟨N,hN⟩ := max_prefix A L
  obtain ⟨M,hM⟩ := max_prefix m L
  obtain ⟨η,hη,h⟩ := min_prefix hδ L
  refine ⟨N,n+M,min η τ,lt_min hη hτ,?_⟩
  intro K P U V σ s t o e a b d w
  obtain ⟨i,hi,x,_,T,sub,mass,disk⟩ := hor
    (w.reduce (by omega) (min_le_right _ _) (Subset.refl _) w.mass le_rfl)
  have left := w.reduce ((hM i hi).trans (Nat.le_add_left M n))
    ((min_le_left _ _).trans (h i hi)) sub
    (mass.trans (Nat.mul_le_mul_right T.card (Nat.le_add_left i I))) (Nat.le_add_right I i)
  obtain ⟨j,hj,z,hz,S,ss,ms,ds⟩ := vert i left.flip
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  have sub' : S.image mirror ⊆ T := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (ss hz)
    rwa [mirror_involutive x]
  refine ⟨j,hj.trans (hN i hi),y,sub hy,S.image mirror,sub'.trans sub,?_,?_⟩
  · rw [card_image_of_injective _ mirror_involutive.injective] at ms ⊢
    exact ms
  intro u hu
  refine ⟨?_,?_⟩
  · have g' := mul_le_mul_of_nonneg_right (small i j hj) w.rad.le
    have b := disk y hy
    rw [norm_sub_rev] at b
    exact (norm_sub_le_norm_sub_add_norm_sub _ (horizontal σ s t x) _).trans
      ((add_le_add (disk u (sub' hu)) b).trans (by linarith only [g']))
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  obtain ⟨u,_,rfl⟩ := mem_image.mp (ss hv)
  rw [mirror_involutive u]
  exact ds _ hv

#print axioms joint_chunk
end Erdos657.Geometry.Shells
