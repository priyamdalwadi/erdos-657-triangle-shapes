import LayoutRemaining

/-! # Uniform graph exclusion when the sum projection preserves distances -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o x y z : Plane K}
  {M N I C H J D : ℕ} {r d δ B η ε : ℝ}

variable {m : ℕ} {F : ℝ}

theorem no_graph_without_tangent (C M : ℕ) (hm : 0 < m) (hf : 1 ≤ F) (B e : ℝ)
    (hb : 0 < B) (he : 0 < e) :
    ∃ n : ℕ, ∃ τ : ℝ, 0 < τ ∧ ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec), s.1*s.2 ≠ 0 →
    let X := horizontal σ s t
    let Y := vertical σ s t
    (∀ x ∈ P, ‖X x‖ ≤ B) → Apart P X e M → ¬ Tangent X Y P F m →
    ¬ Tube.Tube P X Y 1 0 τ := by
  obtain ⟨N,n,τ,pos,force⟩ := tangent_pressure C M 1 hm hf B e hb he
  refine ⟨n,τ,pos,?_⟩
  intro K P hn hp hd σ s t h X Y bound apart avoid thin
  obtain ⟨U,sub,_,hu⟩ := force K P hn hp hd σ s t h bound apart thin
  obtain ⟨T,ts,tm,cancel⟩ := hu U (Subset.refl _) (by simp)
  exact avoid ⟨T,ts.trans sub,tm,cancel⟩

theorem no_graph_clear (C M : ℕ) (hf : 1 ≤ F) (B e : ℝ)
    (hb : 0 < B) (he : 0 < e) :
    ∃ n : ℕ, ∃ τ : ℝ, 0 < τ ∧ ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec), s.1*s.2 ≠ 0 →
    let X := horizontal σ s t
    let Y := vertical σ s t
    (∀ x ∈ P, ‖X x‖ ≤ B) → Apart P X e M → ClearView X Y P F →
    ¬ Tube.Tube P X Y 1 0 τ := by
  obtain ⟨n,τ,pos,test⟩ := no_graph_without_tangent C M (m := 2) (by decide) hf B e hb he
  refine ⟨n,τ,pos,?_⟩
  intro K P hn hp hd σ s t h X Y bound apart vis
  apply test K P hn hp hd σ s t h bound apart
  rintro ⟨T,ts,tm,cancel⟩
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp tm
  exact (cancel x hx y hy ne).not_ge ((le_add_of_nonneg_right (norm_nonneg _)).trans
    (vis x (ts hx) y (ts hy)))

#print axioms no_graph_clear
end Erdos657.Geometry.Shells
