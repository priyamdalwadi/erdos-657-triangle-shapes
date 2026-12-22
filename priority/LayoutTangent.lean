import LayoutExclusion
import GeoTreeAlternative

/-! # Detecting arbitrarily large nearly cancelling families -/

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

def Tangent (X Y : Plane K → ℂ) (U : Finset (Plane K)) (F : ℝ) (m : ℕ) :=
  ∃ T ⊆ U, m ≤ T.card ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
    F*‖X y + Y y - (X x + Y x)‖ < ‖X y-X x‖

theorem tangent_or_visible (X Y : Plane K → ℂ) (hu : U.Nonempty)
    (hf : 1 ≤ F) (hm : 0 < m) :
    Tangent X Y U F m ∨ ∃ T ⊆ U, U.card ≤ m^2*T.card ∧ ClearView X Y T (4*F+1) := by
  let Z := fun x => X x+Y x
  let d (x y) := F*‖Z y - Z x‖
  have h : 0 ≤ F := zero_le_one.trans hf
  have sym (x y) : d x y = d y x := by unfold d; rw [norm_sub_rev]
  have tri (x y z) : d x z ≤ d x y + d y z := by
    unfold d
    rw [← mul_add,add_comm]
    exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) h
  rcases vector_chain U hu d hm (fun _ _ _ _ => mul_nonneg h (norm_nonneg _)) sym
    (fun x _ y _ z _ => tri x y z) X (fun _ => 1) (by intros; norm_num) with
    cancel|⟨T,sub,_,size,close⟩
  · exact Or.inl cancel
  right
  simp only [sum_const,nsmul_eq_mul,mul_one] at size
  refine ⟨T,sub,by exact_mod_cast size,?_⟩
  intro x hx y hy
  have e := close x hx y hy
  have le : ‖Y y-Y x‖ ≤ ‖Z y-Z x‖+‖X y-X x‖ := by
    rw [show Y y-Y x = (Z y-Z x)-(X y-X x) by unfold Z; ring]
    exact norm_sub_le _ _
  unfold d at e
  change ‖X y-X x‖ + ‖Y y-Y x‖ ≤ (4*F+1)*‖Z y-Z x‖
  linarith only [e,le]

theorem Window.restrict_both (w : Window C I n η P U V σ s t o e a b d)
    (hu : U' ⊆ U) (hv : V' ⊆ V) (su : U.card ≤ J*U'.card)
    (sv : V.card ≤ J*V'.card) :
    Window C (I*J) n η P U' V' σ s t o e a b d := by
  refine ⟨w.large,w.proper,w.few,hu.trans w.left,hv.trans w.right,
    w.apart.mono hu hv,?_,?_,w.fst,w.snd,w.rad,w.rad',w.sep,w.small,
    fun _ hh => w.box _ (hu hh),fun _ hh => w.box' _ (hv hh),w.dx,w.dy⟩
  · rw [mul_assoc]
    exact w.mass.trans (Nat.mul_le_mul_left I su)
  rw [mul_assoc]
  exact w.other.trans (Nat.mul_le_mul_left I sv)

#print axioms tangent_or_visible
end Erdos657.Geometry.Shells
