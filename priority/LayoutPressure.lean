import LayoutSparse

/-! # Quantitative tangency for bounded graphs with nontrivial horizontal spread -/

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

open Erdos657.Geometry.Bands
variable {F : ℝ} {m : ℕ}

theorem tangent_pressure (C M D : ℕ) (hm : 0 < m) (hf : 1 ≤ F) (B e : ℝ)
    (hb : 0 < B) (he : 0 < e) :
    ∃ N n : ℕ, ∃ τ : ℝ, 0 < τ ∧ ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec), s.1*s.2 ≠ 0 →
    let X := horizontal σ s t
    let Y := vertical σ s t
    (∀ x ∈ P, ‖X x‖ ≤ B) → Apart P X e M → Tube.Tube P X Y 1 0 τ →
      Concentrated X Y P F m N D := by
  obtain ⟨I,f⟩ := diffuse_exclusion C
  obtain ⟨d,u,hd,_,hu,a,p⟩ := sparse_or_tangent C M I D hm hf B e e hb he he
  obtain ⟨L,g⟩ := f B d hb hd
  obtain ⟨h,v,hh,hs,hv,b,q⟩ := sparse_or_tangent C M L D hm hf B e d hb he hd
  obtain ⟨J,n,k⟩ := g h hh hs
  obtain ⟨r,w,hr,rs,hw,c,l⟩ := sparse_or_tangent C M J D hm hf B e d hb he hd
  obtain ⟨δ,pos,rule⟩ := k r hr rs
  refine ⟨(I+2*(I*M*(C+1)))+(L+2*(L*M*(C+1)))+(J+2*(J*M*(C+1))),a+b+c+n,min (min u v) (min w δ),by positivity,?_⟩
  intro K P hn hp hc σ s t nz X Y box ap thin
  have t₁ := shrink_tube thin (min_le_left _ _)
  have t₂ := shrink_tube thin (min_le_right _ _)
  by_contra bad
  exact rule K P (by omega) hp hc σ s t nz box
    (p K P (by omega) hp hc σ s t nz box ap (shrink_tube t₁ (min_le_left _ _))
      (fun h => bad (h.mono (by omega))))
    (q K P (by omega) hp hc σ s t nz box ap (shrink_tube t₁ (min_le_right _ _))
      (fun h => bad (h.mono (by omega))))
    (l K P (by omega) hp hc σ s t nz box ap (shrink_tube t₂ (min_le_left _ _))
      (fun h => bad (h.mono (by omega))))
    (shrink_tube t₂ (min_le_right _ _))

#print axioms tangent_pressure
end Erdos657.Geometry.Shells
