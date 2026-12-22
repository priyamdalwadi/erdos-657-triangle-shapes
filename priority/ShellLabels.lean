import TubeExact
import RichIncidence
import Erdos657.ChartsExtension

/-! # Two marginal pin estimates on arbitrary embedded samples -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o x y z : Plane K}
  {M N I C H J D : ℕ} {r d δ B η ε : ℝ}


def first (σ : complexField K →+* ℂ) (P : Finset (Plane K)) (x : P) :=
  σ (complexCode x.val)

def second (σ : complexField K →+* ℂ) (P : Finset (Plane K)) (x : P) :=
  σ (complexCode (mirror x.val))

def codes (P : Finset (Plane K)) (x y : P) := lengthLabel x.val y.val

theorem coded (hp : Proper P) (hd : (distances P).card ≤ C*P.card)
    (hn : 0 < P.card) (σ : complexField K →+* ℂ) :
    Charts.Labels (first σ P) (second σ P) (codes P) (C+1) := by
  refine ⟨?_,?_,?_⟩
  · intro i j k h
    exact Subtype.ext (proper_label hp _ i.2 j.2 k.2 h)
  · have sub : (univ ×ˢ univ).image (fun p : P × P => codes P p.1 p.2) ⊆ allLabels P :=
      image_subset_iff.mpr fun p _ => label_mem p.1.2 p.2.2
    have cap : (allLabels P).card ≤ (distances P).card + 1 := card_insert_le _ _
    exact (card_le_card sub).trans (cap.trans (by rw [Fintype.card_coe,add_mul,one_mul]; omega))
  intro x y z w h
  have eq := embedded_product σ (1,1) (0,0) x.val y.val
  have eq' := embedded_product σ (1,1) (0,0) z.val w.val
  change len (x.val,y.val) = len (z.val,w.val) at h
  rw [h] at eq
  have e := congrArg (fun a : ℂ => ‖a‖) (eq.trans eq'.symm)
  simpa only [norm_mul,horizontal,vertical,one_mul,add_zero,first,second] using e

theorem pin_opposite (C H : ℕ) :
    ∃ J n : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ σ : complexField K →+* ℂ, Charts.Opposite (first σ P) (second σ P) H J := by
  obtain ⟨J,n,h⟩ := small_incidence C (resolution C H)
  refine ⟨2*J + 832*(cost C H)^2,n+1,?_⟩
  intro K P hn hp hd σ
  obtain ⟨E,he,hi⟩ := h _ P (by omega) hp hd
  have sp := head_of_incidence (scale_infinite σ)
    (secondary_scale (f := infiniteBin σ) (scale_infinite σ)) (coupled_infinite σ) he hi
  have cp := crossed_of_head hp hd (by omega) (scale_infinite σ) (shifts_infinite σ) sp
  have eq : univ.image (fun x : P => x.val) = P := by ext; simp
  apply Charts.pull_opposite (fun x : P => x.val) Subtype.val_injective
    (A := primary (infiniteBin σ)) (B := secondary (infiniteBin σ))
  · intro i j
    simp only [primary,infiniteBin,complexCode_sub,map_sub,first,Charts.mark]
  · intro i j
    simp only [secondary,infiniteBin,mirror_sub,complexCode_sub,map_sub,second,Charts.mark]
  rw [eq]
  exact cp

#print axioms pin_opposite
end Erdos657.Geometry.Shells
