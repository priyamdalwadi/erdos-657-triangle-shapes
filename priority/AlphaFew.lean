import AlphaCompare
import RevMarked

/-!
# Marked incidences and concentration on two residue classes
-/

noncomputable section
namespace Erdos657.Geometry.Residues
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate WithZero

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {F : Type} [Field F]
  {X Y : Plane K → F} {C M D : ℕ}

theorem few_of_marked {op : ∀ {K : Subfield ℝ}, Quad K → Turn K}
    {f : ∀ {K : Subfield ℝ}, Plane K → Plane K}
    (act : ∀ {K : Subfield ℝ}, Action (K := K) op f)
    (inc : ∀ C W : ℕ, ∃ J n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
      n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
      ∀ L ⊆ P ×ˢ P, ∀ (F : Type) (c : Plane K × Plane K → F),
      (∀ r, J * (L.filter fun p => c p = r).card ≤ P.card^2) →
      ∀ S ⊆ cycles P P, Matches S L →
      (∀ p ∈ S, c (p.1.1,p.2.2) = c (p.1.2,p.2.1)) →
      W * (S.image op).card ≤ P.card^3) : Few (@op) := by
  intro C W
  obtain ⟨J,n,marked⟩ := inc C (8*W)
  let T := 16*W+J+1
  refine ⟨T,n,?_⟩
  intro K P hn hp hd F _ X Y light L sub c inj S hs h same two
  have small (r : F) : J * (L.filter fun p => c p = r).card ≤ P.card^2 := by
    have le : J ≤ T := by unfold T; omega
    refine (Nat.mul_le_mul_right _ le).trans (thin_pairs light ((filter_subset _ _).trans sub) ?_)
    intro x hx z hz w hw i j
    obtain ⟨i,hi⟩ := mem_filter.mp i
    obtain ⟨j,hj⟩ := mem_filter.mp j
    exact inj _ hx _ hz _ hw i j (hi.trans hj.symm)
  have im := marked K P hn hp hd L sub F c small S hs h same
  have comp := comparisons hp light act hs h two
  have size : 16*W ≤ T := by unfold T; omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*T by unfold T; positivity)
  linarith only [Nat.mul_le_mul_left T im,Nat.mul_le_mul_left (2*W) comp,
    Nat.mul_le_mul_right (P.card^3) size]

theorem few_direct : Few (@spin) :=
  few_of_marked (f := fun {_} => id) direct_action marked_image

theorem few_reverse : Few (@revSpin) :=
  few_of_marked (f := @mirror) reverse_action rev_marked_image

#print axioms few_direct
#print axioms few_reverse

end Erdos657.Geometry.Residues
