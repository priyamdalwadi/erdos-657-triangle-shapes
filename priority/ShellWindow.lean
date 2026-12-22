import BandConcentration
import LeadClump

/-! # Separated disks and reflection of both their coordinate charts -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o x y z : Plane K}
  {M N I C H J D : ℕ} {r d δ B η ε : ℝ}
  {a b τ : ℝ} {e : Plane K} {n : ℕ}


structure Window (C I n : ℕ) (η : ℝ) (P U V : Finset (Plane K))
    (σ : complexField K →+* ℂ) (s t : Vec) (o e : Plane K) (a b d : ℝ) : Prop where
  large : n ≤ P.card
  proper : Proper P
  few : (distances P).card ≤ C*P.card
  left : U ⊆ P
  right : V ⊆ P
  apart : Disjoint U V
  mass : P.card ≤ I*U.card
  other : P.card ≤ I*V.card
  fst : s.1 ≠ 0
  snd : s.2 ≠ 0
  rad : 0 < a
  rad' : 0 < b
  sep : 0 < d
  small : 8*(a+b) ≤ d*η
  box : Disk (horizontal σ s t) (vertical σ s t) U o a
  box' : Disk (horizontal σ s t) (vertical σ s t) V e b
  dx : d+a+b ≤ ‖horizontal σ s t e-horizontal σ s t o‖
  dy : d+a+b ≤ ‖vertical σ s t e-vertical σ s t o‖

variable (w : Window C I n η P U V σ s t o e a b d)

include w in
theorem Window.reduce (hn : N ≤ n) (ht : η ≤ τ) (hs : S ⊆ U)
    (hm : P.card ≤ J*S.card) (hj : I ≤ J) :
    Window C J N τ P S V σ s t o e a b d :=
  ⟨hn.trans w.large,w.proper,w.few,hs.trans w.left,w.right,w.apart.mono_left hs,hm,
    w.other.trans (Nat.mul_le_mul_right _ hj),w.fst,w.snd,w.rad,w.rad',w.sep,
    w.small.trans (mul_le_mul_of_nonneg_left ht w.sep.le),
    fun x h => w.box x (hs h),w.box',w.dx,w.dy⟩

theorem reflect_x (σ : complexField K →+* ℂ) (s t : Vec) (x : Plane K) :
    horizontal σ s.swap t.swap (mirror x) = vertical σ s t x := rfl

theorem reflect_y (σ : complexField K →+* ℂ) (s t : Vec) (x : Plane K) :
    vertical σ s.swap t.swap (mirror x) = horizontal σ s t x := by
  simp only [horizontal,vertical,mirror_involutive x,Prod.snd_swap]

theorem reflect_box (h : Disk (horizontal σ s t) (vertical σ s t) U o a) :
    Disk (horizontal σ s.swap t.swap) (vertical σ s.swap t.swap) (U.image mirror)
      (mirror o) a := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  rw [reflect_x,reflect_x,reflect_y,reflect_y]
  exact (h x hx).symm

include w in
theorem Window.flip :
    Window C I n η (P.image mirror) (U.image mirror) (V.image mirror)
      σ s.swap t.swap (mirror o) (mirror e) a b d := by
  obtain ⟨hp,hc,hd⟩ := mirror_data w.proper
  refine ⟨hc.symm ▸ w.large,hp,hd.trans (by rw [hc]; exact w.few),
    image_mono _ w.left,image_mono _ w.right,?_,?_,?_,w.snd,w.fst,w.rad,w.rad',
    w.sep,w.small,reflect_box w.box,reflect_box w.box',?_,?_⟩
  · rw [disjoint_left]
    intro z hz hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,ey⟩ := mem_image.mp hv
    exact disjoint_left.mp w.apart hx (mirror_involutive.injective ey ▸ hy)
  · rw [hc,card_image_of_injective _ mirror_involutive.injective]
    exact w.mass
  · rw [hc,card_image_of_injective _ mirror_involutive.injective]
    exact w.other
  · rw [reflect_x,reflect_x]
    exact w.dy
  · rw [reflect_y,reflect_y]
    exact w.dx

#print axioms Window.flip
end Erdos657.Geometry.Shells
