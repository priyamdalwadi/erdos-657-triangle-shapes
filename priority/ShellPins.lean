import ShellLabels

/-! # A bounded number of annuli catches a positive fraction at both pins -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o x y z : Plane K}
  {M N I C H J D : ℕ} {r d δ B η ε : ℝ}


theorem chart_pins (C H : ℕ) :
    ∃ J n : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ σ : complexField K →+* ℂ,
    Charts.PinnedBins (first σ P) H J ∧ Charts.PinnedBins (second σ P) H J := by
  let A := H * (32*2^2)
  obtain ⟨J,n,opp⟩ := pin_opposite C (Charts.fraction (C+1) A)
  let L := Charts.expense (C+1) A J
  refine ⟨Charts.pinBound (C+1) H L,n+L+4*A+H+1,?_⟩
  intro K P hn hp hd σ
  have hx : Function.Injective (first σ P) :=
    fun _ _ eq => Subtype.ext (complexCode_injective (σ.injective eq))
  have hy : Function.Injective (second σ P) := fun _ _ eq =>
    Subtype.ext (mirror_inj (complexCode_injective (σ.injective eq)))
  have sym (i j : P) : codes P i j = codes P j i := by
    simp only [codes,lengthLabel,Heron.sq,Prod.fst_sub,Prod.snd_sub]
    ring
  have lab := coded hp hd (by omega) σ
  have alt := Charts.either_of_opposite lab hx hy (H := A) (J := J)
    (by rw [Fintype.card_coe]; change L ≤ _; omega)
    (by rw [Fintype.card_coe]; omega) (opp K P (by omega) hp hd σ)
  have sz : H ≤ Fintype.card P := by rw [Fintype.card_coe]; omega
  exact ⟨Charts.individual_pin lab sym hx hy sz alt,Charts.individual_pin lab.swap sym hy hx sz alt.swap⟩

#print axioms chart_pins
end Erdos657.Geometry.Shells
