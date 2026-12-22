import TubeWidth
import TubeCount
import Islands

/-!
# Coordinates on an actual framed sample
-/

noncomputable section
namespace Erdos657.Geometry.Tube
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {C N J W : ℕ}
  {S : Finset (Quad K)} {X : Plane K → ℂ} {r : ℝ}


open Erdos657.Core Erdos657.Geometry.Residues

def horizontal (σ : complexField K →+* ℂ) (s t : Vec) (x : Plane K) : ℂ :=
  s.1 * σ (complexCode x) + t.1

def vertical (σ : complexField K →+* ℂ) (s t : Vec) (x : Plane K) : ℂ :=
  s.2 * σ (complexCode (mirror x)) + t.2

theorem embedded_product (σ : complexField K →+* ℂ) (s t : Vec) (x y : Plane K) :
    (horizontal σ s t x-horizontal σ s t y)*(vertical σ s t x-vertical σ s t y) =
    s.1*s.2 * σ (complexCode (len (x,y),0)) := by
  have e : len (x,y) = Heron.sq (x-y) := by
    simp only [len,Heron.sq,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [e,← norm_product,complexCode_cmul,mirror_sub,complexCode_sub,complexCode_sub,
    map_mul,map_sub,map_sub]
  unfold horizontal vertical
  ring

variable {ι : Type} {T : Finset ι} {d B : ℝ} {M : ℕ}
theorem push_apart (Z : ι → Plane K) (inj : Function.Injective Z)
    (A : ι → Vec) (eq : ∀ i, X (Z i) = (A i).1)
    (hb : 0 < B) (hd : 0 < d) (lt : B*d^2 < 1) (hm : B*(2*B)^2 ≤ M*(1-B*d^2))
    (box : Charts.InBox T A B) (ax : Charts.Axes T A B) :
    Apart (T.image Z) X d M := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  rw [card_image_of_injective _ inj]
  refine (many_far hb hd lt hm box ax i hi).trans (Nat.mul_le_mul_left _ ?_)
  apply card_le_card_of_injOn Z _ inj.injOn
  intro j hj
  obtain ⟨hj,e⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨mem_image_of_mem Z hj,by rw [eq,eq]; exact e⟩

#print axioms embedded_product
#print axioms push_apart
end Erdos657.Geometry.Tube
