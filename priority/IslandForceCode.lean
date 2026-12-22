import IslandForceAsym

/-!
# Short descriptions of cross edges imply high direct multiplicity

The code of an edge can depend on both endpoints jointly. Its only
required property is that equal codes preserve the true length and
place the two matches in the prescribed families. The argument therefore
also applies after arbitrary trimming or subdivision of the coded edges.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {E L : Finset (Plane K × Plane K)}
  {C R H D I : ℕ} {S : Finset (Quad K)} {p : Quad K}
  {α β ι : Type}

variable {A B : Finset (Plane K × Plane K)} {T : ℕ}

def ValidCode (E A B : Finset (Plane K × Plane K)) (f : Plane K × Plane K → α) :=
  ∀ e ∈ E, ∀ e' ∈ E, f e = f e' →
    len e = len e' ∧ (e.1,e'.1) ∈ A ∧ (e.2,e'.2) ∈ B

variable [DecidableEq α] {f : Plane K × Plane K → α}

def pairsOf (E : Finset (Plane K × Plane K)) (f : Plane K × Plane K → α) :=
  (collisions E f).image rev

theorem pairsOf_spec (code : ValidCode E A B f) (h : p ∈ pairsOf E f) :
    p.1 ∈ E ∧ p.2.swap ∈ E ∧ len p.1 = len p.2 ∧
    (p.1.1,p.2.2) ∈ A ∧ (p.1.2,p.2.1) ∈ B := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  obtain ⟨h',same⟩ := mem_filter.mp hp
  obtain ⟨he,he'⟩ := mem_product.mp h'
  obtain ⟨eq,inc⟩ := code _ he _ he' same
  exact ⟨he,he',eq.trans (by
    simp only [rev,len,Prod.fst_swap,Prod.snd_swap,Heron.sq,Prod.fst_sub,Prod.snd_sub]
    ring),inc⟩

theorem pairsOf_sub (code : ValidCode E A B f) (sub : E ⊆ P ×ˢ P) :
    pairsOf E f ⊆ cycles P P := by
  intro p hp
  obtain ⟨a,b,e,_⟩ := pairsOf_spec code hp
  obtain ⟨hy,hx⟩ := mem_product.mp (sub b)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨sub a,mem_product.mpr ⟨hx,hy⟩⟩,e⟩

theorem short_code (hn : 0 < P.card) (many : P.card^2 ≤ I*E.card)
    (small : (E.image f).card ≤ D*P.card) :
    P.card^3 ≤ I^2*D*(pairsOf E f).card := by
  rw [pairsOf,card_image_of_injective _ (Function.LeftInverse.injective (g := rev) rev_rev)]
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ = (P.card^2)^2 := by ring
    _ ≤ (I*E.card)^2 := Nat.pow_le_pow_left many _
    _ = I^2*E.card^2 := mul_pow _ _ _
    _ ≤ I^2*(D*P.card*(collisions E f).card) :=
      Nat.mul_le_mul_left _ ((collision_lower E f).trans (Nat.mul_le_mul_right _ small))
    _ = _ := by ring

theorem code_forces (C R : ℕ) (hr : 0 < R) :
    ∃ n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ A ⊆ P ×ˢ P, ∀ B ⊆ P ×ˢ P, ∀ T : ℕ, 0 < T → T ≤ R →
    R^2*A.card ≤ P.card^2 → T^2*B.card ≤ P.card^2 →
    ∀ E ⊆ P ×ˢ P, (∀ e ∈ E, e.1 ≠ e.2) →
    ∀ (α : Type) [DecidableEq α] (f : Plane K × Plane K → α),
    ValidCode E A B f → ∀ I D H : ℕ, P.card^2 ≤ I*E.card →
    (E.image f).card ≤ D*P.card → 162698884*H*(I^2*D) ≤ R*T^2 →
    P.card^3 ≤ 2*(I^2*D)*(richPart (pairsOf E f) H).card := by
  obtain ⟨n,upper⟩ := asymmetric_upper C R hr
  refine ⟨n+1,?_⟩
  intro K P hn hp hd A ha B hb T ht le sm size E sub ne α inst f code I D H many small limit
  let S := pairsOf E f
  have low_sub : low spin H S ⊆ S := filter_subset _ _
  have directed : Directed (low spin H S) A B := by
    intro p hp
    obtain ⟨he,_,_,a,b⟩ := pairsOf_spec code (low_sub hp)
    exact ⟨ne _ he,a,b⟩
  have few := upper K P (by omega) hp hd A ha B hb T ht le sm size
    (low spin H S) (low_sub.trans (pairsOf_sub code sub)) directed H (low_mult S H)
  have big : P.card^3 ≤ I^2*D*S.card := short_code (by omega) many small
  have split := card_sdiff_add_card_eq_card low_sub
  have lose : 2*(I^2*D)*(low spin H S).card ≤ P.card^3 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < R*T^2 by positivity)
    linarith only [Nat.mul_le_mul_left (2*(I^2*D)) few,Nat.mul_le_mul_right (P.card^3) limit]
  change P.card^3 ≤ 2*(I^2*D)*(S \ low spin H S).card
  linarith only [big,lose,congrArg (fun t => 2*(I^2*D)*t) split]

#print axioms code_forces
end Erdos657.Geometry.IslandForce
