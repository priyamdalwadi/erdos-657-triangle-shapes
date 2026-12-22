import BandDiffuse

/-!
# Reduction of graph exclusion to two separated concentrations

Failure of any one of the three horizontal dispersion tests yields
two separated disks. The mass requirement is fixed before the radius
at each step.
-/

noncomputable section
namespace Erdos657.Geometry.Bands
open Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {X : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {g : Turn K} {p : Quad K}
  {M C H J D : ℕ} {r d δ B η ε : ℝ}


variable {Z : Plane K → ℂ} {a : Plane K → Plane K}
  {S : Finset (Plane K)} {b c u : ℂ} {x y : Plane K}

variable {U V : Finset (Plane K)} {h τ : ℝ} {I : ℕ}


def IslandGap : Prop :=
  ∀ C I : ℕ, ∀ B e : ℝ, 0 < B → 0 < e →
  ∃ r τ : ℝ, 0 < r ∧ 0 < τ ∧ ∃ n : ℕ,
  ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec), s.1*s.2 ≠ 0 →
    let X := horizontal σ s t
    let Y := vertical σ s t
    (∀ x ∈ P, ‖X x‖ ≤ B) → Tube.Tube P X Y 1 0 τ → ¬ Islands P X e r I

theorem shrink_tube {a b : ℂ} (line : Tube.Tube P X Z a b δ) (le : δ ≤ τ) :
    Tube.Tube P X Z a b τ := fun y hy => (line y hy).trans le

theorem dispersion (gap : IslandGap) (C M J : ℕ) (B e w : ℝ)
    (hb : 0 < B) (he : 0 < e) (hw : 0 < w) :
    ∃ r τ : ℝ, 0 < r ∧ 4*r ≤ w ∧ 0 < τ ∧ ∃ n : ℕ,
    ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec), s.1*s.2 ≠ 0 →
    let X := horizontal σ s t
    let Y := vertical σ s t
    (∀ x ∈ P, ‖X x‖ ≤ B) → Apart P X e M → Tube.Tube P X Y 1 0 τ → Sparse P X r J := by
  obtain ⟨u,v,hu,hv,n,rule⟩ := gap C (J+2*(J*M*(C+1))) B e hb he
  let r := min u (w/4)
  have hr : 0 < r := by unfold r; positivity
  have sm : 4*r ≤ w := by linarith only [show r ≤ w/4 from min_le_right _ _]
  let τ := min v (r^2/(8*B))
  refine ⟨r,τ,hr,sm,by unfold τ; positivity,n+1,?_⟩
  intro K P hn hp hd σ s t nz X Y box ap thin
  have sq : ApproxSquare P X r := by
    refine approx_square box thin ?_ (by simp) ?_
    · intro x _ y _ z _ f _ eq
      unfold X Y
      rw [embedded_product,embedded_product,eq]
    rw [norm_one,one_mul,mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 8*B)).mp (min_le_right _ _)
  by_contra bad
  obtain ⟨x,hx,y,hy,sep,large,large'⟩ := islands hp hd (by omega) sq bad hr ap
  have incl (z : Plane K) : (P.filter fun i => ‖X i-X z‖ ≤ 10*r) ⊆
      P.filter fun i => ‖X i-X z‖ ≤ 10*u := by
    intro i hi
    obtain ⟨hi,le⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,le.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))⟩
  exact rule K P (by omega) hp hd σ s t nz box (shrink_tube thin (min_le_left _ _))
    ⟨x,hx,y,hy,sep,large.trans (Nat.mul_le_mul_left _ (card_le_card (incl x))),
      large'.trans (Nat.mul_le_mul_left _ (card_le_card (incl y)))⟩

theorem apart_exclusion (gap : IslandGap) (C M : ℕ) (B e : ℝ)
    (hb : 0 < B) (he : 0 < e) :
    ∃ n : ℕ, ∃ τ : ℝ, 0 < τ ∧ ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec), s.1*s.2 ≠ 0 →
    let X := horizontal σ s t
    let Y := vertical σ s t
    (∀ x ∈ P, ‖X x‖ ≤ B) → Apart P X e M → ¬ Tube.Tube P X Y 1 0 τ := by
  obtain ⟨I,f⟩ := diffuse_exclusion C
  obtain ⟨d,u,hd,_,hu,a,p⟩ := dispersion gap C M I B e e hb he he
  obtain ⟨L,g⟩ := f B d hb hd
  obtain ⟨h,v,hh,hs,hv,b,q⟩ := dispersion gap C M L B e d hb he hd
  obtain ⟨J,n,k⟩ := g h hh hs
  obtain ⟨r,w,hr,rs,hw,c,l⟩ := dispersion gap C M J B e d hb he hd
  obtain ⟨δ,pos,rule⟩ := k r hr rs
  refine ⟨a+b+c+n,min (min u v) (min w δ),by positivity,?_⟩
  intro K P hn hp hc σ s t nz X Y box ap thin
  have t₁ := shrink_tube thin (min_le_left _ _)
  have t₂ := shrink_tube thin (min_le_right _ _)
  exact rule K P (by omega) hp hc σ s t nz box
    (p K P (by omega) hp hc σ s t nz box ap (shrink_tube t₁ (min_le_left _ _)))
    (q K P (by omega) hp hc σ s t nz box ap (shrink_tube t₁ (min_le_right _ _)))
    (l K P (by omega) hp hc σ s t nz box ap (shrink_tube t₂ (min_le_left _ _)))
    (shrink_tube t₂ (min_le_right _ _))

#print axioms apart_exclusion
end Erdos657.Geometry.Bands
