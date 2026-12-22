import TubeCells

/-!
# Diffuse labels with approximate agreement on both matches
-/

noncomputable section
namespace Erdos657.Geometry.Tube
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {C N J W : ℕ}
  {S : Finset (Quad K)} {X : Plane K → ℂ} {r : ℝ}
def Sparse (P : Finset (Plane K)) (X : Plane K → ℂ) (r : ℝ) (J : ℕ) :=
  ∀ x ∈ P, J * (P.filter fun y => ‖X y-X x‖ ≤ 4*r).card ≤ P.card

def mark (X : Plane K → ℂ) (r : ℝ) (b : Offset) (p : Plane K × Plane K) :=
  mesh r b (X p.2-X p.1)

def Close (X : Plane K → ℂ) (r : ℝ) (p : Quad K) :=
  ‖(X p.2.2-X p.1.1) - (X p.2.1-X p.1.2)‖ ≤ r

def Counts (op : ∀ {K : Subfield ℝ}, Quad K → Turn K) (C W J n : ℕ) :=
  ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    ∀ L ⊆ P ×ˢ P, ∀ (F : Type) (c : Plane K × Plane K → F),
    (∀ r, J * (L.filter fun p => c p = r).card ≤ P.card^2) →
    ∀ S ⊆ cycles P P, Matches S L →
    (∀ p ∈ S, c (p.1.1,p.2.2) = c (p.1.2,p.2.1)) →
    W * (S.image op).card ≤ P.card^3

variable {op : ∀ {K : Subfield ℝ}, Quad K → Turn K}

theorem mark_size (hr : 0 < r) (sp : Sparse P X r J) (b : Offset) (u : ℤ × ℤ) :
    J * ((P ×ˢ P).filter fun p => mark X r b p = u).card ≤ P.card^2 := by
  refine Residues.count_rows (filter_subset _ _) fun x hx => ?_
  let T := (P ×ˢ P).filter fun p => mark X r b p = u
  rcases (P.filter fun y => (x,y) ∈ T).eq_empty_or_nonempty with he|⟨w,hw⟩
  · rw [he,card_empty,mul_zero]; exact Nat.zero_le _
  obtain ⟨hw,ew⟩ := mem_filter.mp hw
  refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans (sp w hw)
  intro y hy
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  have e : mark X r b (x,y) = mark X r b (x,w) :=
    (mem_filter.mp ey).2.trans (mem_filter.mp ew).2.symm
  exact mem_filter.mpr ⟨hy,by
    simpa only [sub_sub_sub_cancel_right] using
      mesh_diam (z := X y-X x) (w := X w-X x) (b := b) hr e⟩

theorem close_image (inc : Counts (@op) C W J N) (hn : N ≤ P.card)
    (hp : Proper P) (hd : (distances P).card ≤ C*P.card) (hr : 0 < r)
    (sp : Sparse P X r J) (sub : S ⊆ cycles P P) (m : Matches S (P ×ˢ P))
    (h : ∀ p ∈ S, Close X r p) : W * (S.image op).card ≤ 4 * P.card^3 := by
  let B : Finset Offset := univ
  let T := fun b => S.filter fun p => mark X r b (p.1.1,p.2.2) = mark X r b (p.1.2,p.2.1)
  have cover : S.image op ⊆ B.biUnion (fun b => (T b).image op) := by
    intro g hg
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hg
    obtain ⟨b,e⟩ := mesh_close hr (h p hp')
    exact mem_biUnion.mpr ⟨b,mem_univ _,mem_image_of_mem _ (mem_filter.mpr ⟨hp',e⟩)⟩
  refine (Nat.mul_le_mul_left W ((card_le_card cover).trans card_biUnion_le)).trans ?_
  have size : B.card = 4 := by simp [B,Offset]
  rw [mul_sum,← size,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun b _ => ?_
  refine inc K P hn hp hd _ (Subset.refl _) _ (mark X r b) ?_ _
    ((filter_subset _ _).trans sub) (fun p h => m p (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2)
  intro u
  convert mark_size hr sp b u using 1
  congr! 4

#print axioms close_image
end Erdos657.Geometry.Tube
