import LayoutTangent

/-! # One of the two disks has cancelling chords in every large subset -/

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
open Erdos657.Geometry.Tree Erdos657.Geometry.IslandForce
variable {U' V' W : Finset (Plane K)}
  {u v : ℂ} {i L k : ℕ} {Q A₀ G : ℝ} {l : ℕ → Plane K → Plane K × ℝ}
  {h q : ℕ → ℕ}
  {label : ℕ → Plane K → Bool × (Plane K × ℝ)} {R : ℕ → Plane K → ℝ}
  {c : Plane K → Plane K} {Z : Plane K → ℂ}

variable {F : ℝ} {m : ℕ}

def Persistent (X Y : Plane K → ℂ) (U : Finset (Plane K)) (F : ℝ) (m J : ℕ) :=
  ∀ S ⊆ U, U.card ≤ J*S.card → Tangent X Y S F m

theorem forced_tangent (C I J : ℕ) (hm : 0 < m) (hf : 1 ≤ F) (hd : 0 < d) (ha : 0 < A₀) :
    ∃ n : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ {K : Subfield ℝ} {P U V : Finset (Plane K)}
      {σ : complexField K →+* ℂ} {s t : Vec} {o e : Plane K} {r : ℝ},
    Window C I n η P U V σ s t o e (12*r) (12*r) d →
    let X := horizontal σ s t
    let Y := vertical σ s t
    o ∈ P → e ∈ P → (∀ x ∈ P, ‖X x‖ ≤ A₀) → Tube.Tube P X Y 1 0 r →
      Persistent X Y U F m J ∨ Persistent X Y V F m J := by
  obtain ⟨n,η,hη,test⟩ := visible_disks C (I*J*m^2) (F := 4*F+1) (by linarith) hd ha
  refine ⟨n+1,η,hη,?_⟩
  intro K P U V σ s t o e r w X Y ho he bound thin
  by_contra! bad
  obtain ⟨u,v⟩ := bad
  unfold Persistent at u v
  push Not at u v
  obtain ⟨S,ss,sm,ns⟩ := u
  obtain ⟨T,ts,tm,nt⟩ := v
  have w' := w.restrict_both ss ts sm tm
  have pos : 0 < P.card := (Nat.zero_lt_succ _).trans_le w.large
  have s₁ := card_pos.mp (Nat.pos_of_mul_pos_left (pos.trans_le w'.mass))
  have t₁ := card_pos.mp (Nat.pos_of_mul_pos_left (pos.trans_le w'.other))
  obtain ⟨U',us,um,lu⟩ := (tangent_or_visible X Y s₁ hf hm).resolve_left ns
  obtain ⟨V',vs,vm,lv⟩ := (tangent_or_visible X Y t₁ hf hm).resolve_left nt
  have good := w'.restrict_both us vs um vm
  exact test (good.reduce (Nat.le_succ n) le_rfl (Subset.refl _) good.mass le_rfl)
    ho he bound thin lu lv

#print axioms forced_tangent
end Erdos657.Geometry.Shells
