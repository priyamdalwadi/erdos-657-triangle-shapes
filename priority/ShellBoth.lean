import ShellPartition
import BandIslands

/-! # Two simultaneous partitions of the separated concentrations -/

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


theorem Window.exchange (w : Window C I n η P U V σ s t o e a b d) :
    Window C I n η P V U σ s t e o b a d := by
  refine ⟨w.large,w.proper,w.few,w.right,w.left,w.apart.symm,w.other,w.mass,w.fst,w.snd,
    w.rad',w.rad,w.sep,?_,w.box',w.box,?_,?_⟩
  · rw [add_comm b]
    exact w.small
  · rw [norm_sub_rev,add_right_comm]
    exact w.dx
  rw [norm_sub_rev,add_right_comm]
  exact w.dy

def Split (X Y : Plane K → ℂ) (U : Finset (Plane K)) (B : ℝ) (H D N : ℕ) :=
  ∃ S A, Clusters X Y U S B H D N A

theorem both_disks (C I H D : ℕ) (big : 3 ≤ B) :
    ∃ N n : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ {K : Subfield ℝ} {P U V : Finset (Plane K)}
      {σ : complexField K →+* ℂ} {s t : Vec} {o e : Plane K} {a b d : ℝ},
      Window C I n η P U V σ s t o e a b d →
      let X := horizontal σ s t
      let Y := vertical σ s t
      Split X Y U B H D N ∧ Split X Y V B H D N := by
  obtain ⟨N,n,η,hη,test⟩ := separated_disks C I H D big
  exact ⟨N,n,η,hη,fun w => ⟨test w,test w.exchange⟩⟩

theorem tube_pair (thin : Tube.Tube P X Y 1 0 r) (hx : x ∈ P) (hy : y ∈ P) :
    ‖Y x-Y y‖ ≤ ‖X x-X y‖+2*r ∧ ‖X x-X y‖ ≤ ‖Y x-Y y‖+2*r := by
  have a : ‖Y x-X x‖ ≤ r := by simpa using thin x hx
  have b : ‖Y y-X y‖ ≤ r := by simpa using thin y hy
  constructor
  · rw [norm_sub_rev] at b
    linarith only [a,b,norm_sub_le_norm_sub_add_norm_sub (Y x) (X x) (Y y),
      norm_sub_le_norm_sub_add_norm_sub (X x) (X y) (Y y)]
  rw [norm_sub_rev] at a
  linarith only [a,b,norm_sub_le_norm_sub_add_norm_sub (X x) (Y x) (X y),
    norm_sub_le_norm_sub_add_norm_sub (Y x) (Y y) (X y)]

theorem tube_islands (hp : Proper P) (hd : (distances P).card ≤ C*P.card)
    (hn : n ≤ P.card) (h₁ : s.1 ≠ 0) (h₂ : s.2 ≠ 0)
    (hr : 0 < r) (sm : 100*r ≤ d) (small : 400*r ≤ d*η)
    (thin : Tube.Tube P (horizontal σ s t) (vertical σ s t) 1 0 r)
    (isl : Islands P (horizontal σ s t) d r I) :
    ∃ U V o e, Window C I n η P U V σ s t o e (12*r) (12*r) (d/2) ∧ o ∈ P ∧ e ∈ P := by
  obtain ⟨x,hx,y,hy,far,left,right⟩ := isl
  let X := horizontal σ s t
  let Z (p : Plane K) := P.filter fun z => ‖X z-X p‖ ≤ 10*r
  have box (p) (h : p ∈ P) : Disk X (vertical σ s t) (Z p) p (12*r) := by
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    change ‖horizontal σ s t z-horizontal σ s t p‖ ≤ 10*r at hz'
    change ‖horizontal σ s t z-horizontal σ s t p‖ ≤ _ ∧ _
    constructor <;> linarith only [hr,hz',(tube_pair thin hz h).1]
  refine ⟨Z x,Z y,x,y,⟨hn,hp,hd,filter_subset _ _,filter_subset _ _,?_,left,right,h₁,h₂,
    by positivity,by positivity,by linarith,by linarith,box x hx,box y hy,by linarith,?_⟩,hx,hy⟩
  · refine disjoint_left.mpr fun z hz h => ?_
    have sx : ‖X z-X x‖ ≤ 10*r := (mem_filter.mp hz).2
    have sy : ‖X z-X y‖ ≤ 10*r := (mem_filter.mp h).2
    change d ≤ ‖X y-X x‖ at far
    rw [norm_sub_rev] at sy
    linarith only [far,hr,sm,sx,sy,norm_sub_le_norm_sub_add_norm_sub (X y) (X z) (X x)]
  linarith only [far,hr,sm,(tube_pair thin hy hx).2]

#print axioms both_disks
#print axioms tube_islands
end Erdos657.Geometry.Shells
