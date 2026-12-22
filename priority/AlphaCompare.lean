import AlphaDomain

/-!
# Bounding the comparisons using two classes per motion
-/

noncomputable section
namespace Erdos657.Geometry.Residues
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate WithZero

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {F : Type} [Field F]
  {X Y : Plane K → F} {C M D : ℕ}

variable {op : Quad K → Turn K} {f : Plane K → Plane K} {S : Finset (Quad K)}
  {L : Finset (Plane K × Plane K)} {J : ℕ}

theorem fiber_bound (act : Action op f) (sub : S ⊆ cycles P P)
    (h : Matches S L) {A B : Turn K → F × F} (g : Turn K)
    (few : ∀ p ∈ S, op p = g →
      ((X p.1.1,Y p.1.1) = A g ∨ (X p.1.1,Y p.1.1) = B g) ∧
      ((X p.1.2,Y p.1.2) = A g ∨ (X p.1.2,Y p.1.2) = B g)) :
    (S.filter fun p => op p = g).card ≤
      4 * (part P f X Y A g).offDiag.card + 4 * (part P f X Y B g).offDiag.card + 4 := by
  let U := part P f X Y A g
  let V := part P f X Y B g
  let D := U ∪ V
  let R := S.filter fun p => op p = g
  have hits (p : Quad K) (hp : p ∈ R) :
      Hit g (f p.1.1) p.2.2 ∧ Hit g (f p.1.2) p.2.1 := by
    obtain ⟨hp,e⟩ := mem_filter.mp hp
    rw [← e]
    exact act.hits p (h p hp).1
  have mem {x z} (hx : x ∈ P) (hz : z ∈ P) (e : Hit g (f x) z)
      (d : (X x,Y x) = A g ∨ (X x,Y x) = B g) : x ∈ D := by
    rcases d with d|d
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,d,z,hz,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,d,z,hz,e⟩)
  have r : R.card ≤ (D ×ˢ D).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨a,b⟩ := hits p hp
      obtain ⟨hp,e⟩ := mem_filter.mp hp
      obtain ⟨d,l⟩ := few p hp e
      obtain ⟨i,j⟩ := mem_product.mp (mem_filter.mp (sub hp)).1
      obtain ⟨hx,hy⟩ := mem_product.mp i
      obtain ⟨hw,hz⟩ := mem_product.mp j
      exact mem_product.mpr ⟨mem hx hz a d,mem hy hw b l⟩
    intro p hp q hq e
    obtain ⟨a,b⟩ := hits p hp
    obtain ⟨c,d⟩ := hits q hq
    change p.1 = q.1 at e
    rw [e] at a b
    unfold Hit at a b c d
    exact Prod.ext e (Prod.ext (complexCode_injective (b.trans d.symm))
      (complexCode_injective (a.trans c.symm)))
  rw [card_product,← sq] at r
  rw [offDiag_card,offDiag_card]
  exact (r.trans (Nat.pow_le_pow_left (card_union_le U V) 2)).trans (two_squares _ _)

theorem comparisons (hp : Proper P) (light : ¬ Heavy P X Y J)
    (act : Action op f) (sub : S ⊆ cycles P P) (h : Matches S L)
    (few : ∀ g : Turn K, ∃ a b : F × F, ∀ p ∈ S, op p = g →
        ((X p.1.1,Y p.1.1) = a ∨ (X p.1.1,Y p.1.1) = b) ∧
        ((X p.1.2,Y p.1.2) = a ∨ (X p.1.2,Y p.1.2) = b)) :
    J * S.card ≤ 8 * P.card^3 + 4 * J * (S.image op).card := by
  choose A B hab using few
  have sum := sum_le_sum (s := S.image op) fun g _ =>
    fiber_bound (X := X) (Y := Y) act sub h (A := A) (B := B) g (hab g)
  have maps : Set.MapsTo op (S : Set (Quad K)) (S.image op) := fun _ hx => mem_image_of_mem _ hx
  rw [← card_eq_sum_card_fiberwise maps,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    sum_const,smul_eq_mul] at sum
  have ha := part_cost hp light act sub h A
  have hb := part_cost hp light act sub h B
  linarith only [Nat.mul_le_mul_left J sum,ha,hb]

#print axioms comparisons

end Erdos657.Geometry.Residues
