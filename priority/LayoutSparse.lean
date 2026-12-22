import LayoutPersistent

/-! # A canceling family inside a positive fraction of the sample -/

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

def Concentrated (X Y : Plane K → ℂ) (P : Finset (Plane K)) (F : ℝ) (m I J : ℕ) :=
  ∃ U ⊆ P, P.card ≤ I*U.card ∧ Persistent X Y U F m J

theorem Concentrated.mono (h : Concentrated X Y P F m I J) (hi : I ≤ N) :
    Concentrated X Y P F m N J := by
  obtain ⟨U,hu,hc,h⟩ := h
  exact ⟨U,hu,hc.trans (Nat.mul_le_mul_right _ hi),h⟩

theorem island_tangent (C I J : ℕ) (hm : 0 < m) (hf : 1 ≤ F) (hd : 0 < d) (ha : 0 < A₀) :
    ∃ r : ℝ, 0 < r ∧ ∃ n : ℕ,
    ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec), s.1*s.2 ≠ 0 →
    let X := horizontal σ s t
    let Y := vertical σ s t
    (∀ x ∈ P, ‖X x‖ ≤ A₀) → Tube.Tube P X Y 1 0 r →
    Islands P X d r I → Concentrated X Y P F m I J := by
  obtain ⟨n,η,hη,force⟩ := forced_tangent C I J hm hf (half_pos hd) ha
  let r := min (d/100) (d*η/400)
  have hr : 0 < r := by unfold r; positivity
  have sm : 100*r ≤ d := by linarith only [show r ≤ d/100 from min_le_left _ _]
  have tiny : 400*r ≤ d*η := by linarith only [show r ≤ d*η/400 from min_le_right _ _]
  refine ⟨r,hr,n,?_⟩
  intro K P hn hp few σ s t nz X Y bound thin isl
  obtain ⟨U,V,o,e,w,ho,he⟩ := tube_islands hp few hn (left_ne_zero_of_mul nz)
    (right_ne_zero_of_mul nz) hr sm tiny thin isl
  rcases force w ho he bound thin with l|l
  · exact ⟨U,w.left,w.mass,l⟩
  exact ⟨V,w.right,w.other,l⟩

theorem sparse_or_tangent (C M J D : ℕ) (hm : 0 < m) (hf : 1 ≤ F) (B e w : ℝ)
    (hb : 0 < B) (he : 0 < e) (hw : 0 < w) :
    ∃ r τ : ℝ, 0 < r ∧ 4*r ≤ w ∧ 0 < τ ∧ ∃ n : ℕ,
    ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec), s.1*s.2 ≠ 0 →
    let X := horizontal σ s t
    let Y := vertical σ s t
    (∀ x ∈ P, ‖X x‖ ≤ B) → Apart P X e M → Tube.Tube P X Y 1 0 τ →
      ¬ Concentrated X Y P F m (J+2*(J*M*(C+1))) D → Sparse P X r J := by
  obtain ⟨u,hu,n,rule⟩ := island_tangent C (J+2*(J*M*(C+1))) D hm hf he hb
  let r := min u (w/4)
  have hr : 0 < r := by unfold r; positivity
  have sm : 4*r ≤ w := by linarith only [show r ≤ w/4 from min_le_right _ _]
  let τ := min u (r^2/(8*B))
  refine ⟨r,τ,hr,sm,by unfold τ; positivity,n+1,?_⟩
  intro K P hn hp hd σ s t nz X Y box ap thin no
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
  apply no
  exact rule K P (by omega) hp hd σ s t nz box (shrink_tube thin (min_le_left _ _))
    ⟨x,hx,y,hy,sep,large.trans (Nat.mul_le_mul_left _ (card_le_card (incl x))),
      large'.trans (Nat.mul_le_mul_left _ (card_le_card (incl y)))⟩

#print axioms sparse_or_tangent
end Erdos657.Geometry.Shells
