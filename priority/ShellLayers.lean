import ShellCoupled

/-! # Simultaneous choices for any finite number of partition levels -/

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


def room (q : ℕ → ℕ) (L : ℕ) := ∏ i ∈ range L, (q i+1)

def Layers (X Y : Plane K → ℂ) (U V : Finset (Plane K))
    (R D L : ℕ) (f : ℕ → ℝ) (q : ℕ → ℕ) : Prop :=
  ∀ i < L, Split X Y U (f (room q L)) (R*room q i) D (q i) ∧
           Split X Y V (f (room q L)) (R*room q i) D (q i)

def prepend (j : ℕ) (q : ℕ → ℕ) : ℕ → ℕ
  | 0 => j
  | i+1 => q i

theorem room_succ (j : ℕ) (q : ℕ → ℕ) (i : ℕ) :
    room (prepend j q) (i+1) = (j+1)*room q i := by
  simp only [room,prod_range_succ',prepend]
  ring

variable {f : ℕ → ℝ} {R L : ℕ} {q : ℕ → ℕ} {j : ℕ}

theorem Layers.add (later : Layers X Y U V (R*(j+1)) D L
    (fun i => f ((j+1)*i)) q)
    (first : Split X Y U B R D j ∧ Split X Y V B R D j)
    (small : f ((j+1)*room q L) ≤ B) :
    Layers X Y U V R D (L+1) f (prepend j q) := by
  intro i hi
  rw [room_succ]
  cases i with
  | zero =>
    rw [show room (prepend j q) 0 = 1 by simp [room],mul_one]
    exact ⟨first.1.weaken small le_rfl,first.2.weaken small le_rfl⟩
  | succ i =>
    rw [room_succ,← mul_assoc]
    exact later i (by omega)

theorem layer_selection (C I R D L : ℕ) (hf : ∀ i, 3 ≤ f i) :
    ∃ M n : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ {K : Subfield ℝ} {P U V : Finset (Plane K)}
      {σ : complexField K →+* ℂ} {s t : Vec} {o e : Plane K} {a b d : ℝ},
      Window C I n η P U V σ s t o e a b d →
      ∃ q : ℕ → ℕ, room q L ≤ M ∧
        Layers (horizontal σ s t) (vertical σ s t) U V R D L f q := by
  induction L generalizing R f with
  | zero =>
    exact ⟨1,0,1,zero_lt_one,fun _ => ⟨fun _ => 0,by simp [room],by simp [Layers]⟩⟩
  | succ L ih =>
    choose A m δ pos rest using fun j : ℕ =>
      ih (R*(j+1)) (f := fun i => f ((j+1)*i)) (fun _ => hf _)
    have major (j) : ∃ r : ℝ, 3 ≤ r ∧ ∀ i ≤ A j, f ((j+1)*i) ≤ r := by
      obtain ⟨k,_,bound⟩ := exists_max_image (range (A j+1)) (fun i => f ((j+1)*i)) (by simp)
      exact ⟨f ((j+1)*k),hf _,fun i hi => bound i (mem_range.mpr (by omega))⟩
    choose g hg ge using major
    obtain ⟨J,n,τ,hτ,first⟩ := adaptive_pair C I R D hg
    obtain ⟨N,hN⟩ := max_prefix A J
    obtain ⟨M,hM⟩ := max_prefix m J
    obtain ⟨η,hη,h⟩ := min_prefix pos J
    refine ⟨(J+1)*N,n+M,min η τ,lt_min hη hτ,?_⟩
    intro K P U V σ s t o e a b d w
    obtain ⟨j,hj,head⟩ := first
      (w.reduce (by omega) (min_le_right _ _) (Subset.refl _) w.mass le_rfl)
    obtain ⟨q,hq,tail⟩ := rest j (w.reduce ((hM j hj).trans (Nat.le_add_left _ _))
      ((min_le_left _ _).trans (h j hj)) (Subset.refl _) w.mass le_rfl)
    refine ⟨prepend j q,?_,Layers.add tail head (ge j _ hq)⟩
    rw [room_succ]
    exact Nat.mul_le_mul (Nat.succ_le_succ hj) (hq.trans (hN j hj))

#print axioms layer_selection
end Erdos657.Geometry.Shells
