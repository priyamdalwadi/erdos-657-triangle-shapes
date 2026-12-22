import ShellSlice

/-! # Simultaneous shells in the two coordinates -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o x y z : Plane K}
  {M N I C H J D : ℕ} {r d δ B η ε : ℝ}


def gap (X Y : Plane K → ℂ) (x y : Plane K) := max ‖X x-X y‖ ‖Y x-Y y‖

theorem two_shells (C I : ℕ) :
    ∃ J n : ℕ, ∀ K : Subfield ℝ, ∀ P U : Finset (Plane K),
    n ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    U ⊆ P → P.card ≤ I*U.card → ∀ o ∈ P, o ∉ U →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec), s.1 ≠ 0 → s.2 ≠ 0 →
    let X := horizontal σ s t
    let Y := vertical σ s t
    ∃ S ⊆ U, P.card ≤ J*S.card ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ x ∈ S, (a ≤ ‖X x-X o‖ ∧ ‖X x-X o‖ ≤ 3*a) ∧
        b ≤ ‖Y x-Y o‖ ∧ ‖Y x-Y o‖ ≤ 3*b := by
  obtain ⟨L,m,pre⟩ := chart_pins C (I+1)
  obtain ⟨J,n,post⟩ := chart_pins C (L+1)
  refine ⟨J,n+m+1,?_⟩
  intro K P U hn hp hd hu hm o ho no σ s t h₁ h₂ X Y
  have pos : 0 < P.card := by omega
  have hx : Function.Injective (first σ P) :=
    fun _ _ eq => Subtype.ext (complexCode_injective (σ.injective eq))
  have hy : Function.Injective (second σ P) := fun _ _ eq =>
    Subtype.ext (mirror_inj (complexCode_injective (σ.injective eq)))
  obtain ⟨T,ht,mt,a,ap,ax⟩ := pinned_slice (X := X) (b := t.1) pos hu ho no hm hx
    (pre K P (by omega) hp hd σ).1 h₁ (fun _ => rfl)
  obtain ⟨S,hs,ms,b,bp,by'⟩ := pinned_slice (X := Y) (b := t.2) pos (ht.trans hu)
    ho (fun h => no (ht h)) mt hy (post K P (by omega) hp hd σ).2 h₂ (fun _ => rfl)
  exact ⟨S,hs.trans ht,ms,a,b,ap,bp,fun x h => ⟨ax x (hs h),by' x h⟩⟩

theorem shell (C I : ℕ) :
    ∃ J n : ℕ, ∀ K : Subfield ℝ, ∀ P U : Finset (Plane K),
    n ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    U ⊆ P → P.card ≤ I*U.card → ∀ o ∈ P, o ∉ U →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec), s.1 ≠ 0 → s.2 ≠ 0 →
    let X := horizontal σ s t
    let Y := vertical σ s t
    ∃ S ⊆ U, P.card ≤ J*S.card ∧ ∃ a : ℝ, 0 < a ∧
      ∀ x ∈ S, a ≤ gap X Y x o ∧ gap X Y x o ≤ 3*a := by
  obtain ⟨J,n,h⟩ := two_shells C I
  refine ⟨J,n,?_⟩
  intro K P U hn hp hd hu hm o ho no σ s t h₁ h₂ X Y
  obtain ⟨S,hs,ms,a,b,ha,hb,g⟩ := h K P U hn hp hd hu hm o ho no σ s t h₁ h₂
  refine ⟨S,hs,ms,max a b,lt_max_of_lt_left ha,?_⟩
  intro x hx
  obtain ⟨⟨l,r⟩,l',r'⟩ := g x hx
  exact ⟨max_le_max l l', max_le (r.trans (by gcongr; exact le_max_left a b))
    (r'.trans (by gcongr; exact le_max_right a b))⟩

#print axioms two_shells
#print axioms shell
end Erdos657.Geometry.Shells
