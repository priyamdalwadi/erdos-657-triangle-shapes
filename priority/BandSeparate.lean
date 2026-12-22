import BandUniform
import BandReturn

/-! # Finding a separated pair of returning matches -/

noncomputable section
namespace Erdos657.Geometry.Bands
open Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {X : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {g : Turn K} {p : Quad K}
  {M C H J D : ℕ} {r d δ B η ε : ℝ}


variable {Z : Plane K → ℂ} {a : Plane K → Plane K}
  {S : Finset (Plane K)} {b c u : ℂ} {x y : Plane K}

variable {U V : Finset (Plane K)} {h τ : ℝ} {I : ℕ}


theorem separated_return {G : Finset (Turn K)} (hp : Proper P) (sub : U ⊆ P)
    (hn : 0 < P.card) (hh : 0 < h) (sp : Sparse P X h (D+1))
    (many : P.card^3 ≤ D*(comparisons U revSpin G).card) :
    ∃ p ∈ comparisons U revSpin G, h ≤ ‖X p.1.2-X p.1.1‖ := by
  by_contra! near
  let A := (P ×ˢ P).filter fun e => ‖X e.2-X e.1‖ ≤ 4*h
  have incl : comparisons U revSpin G ⊆ (cycles P P).filter fun p => p.1 ∈ A := by
    intro p hp
    obtain ⟨mem,eq⟩ := mem_filter.mp (mem_filter.mp hp).1
    have pair := product_subset_product sub sub
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨product_subset_product pair pair mem,eq⟩,
      mem_filter.mpr ⟨pair (mem_product.mp mem).1,by linarith only [near p hp,hh]⟩⟩
  have upper := (card_le_card incl).trans (cycles_source hp A)
  have maps : Set.MapsTo Prod.fst (A : Set (PairSite K)) (P : Set (Plane K)) :=
    fun _ he => (mem_product.mp (mem_filter.mp he).1).1
  have each (x) (hx : x ∈ P) : (D+1)*(A.filter fun p => p.1 = x).card ≤ P.card := by
    refine (Nat.mul_le_mul_left _ ?_).trans (sp x hx)
    apply card_le_card_of_injOn Prod.snd
    · intro e he
      obtain ⟨he,eq⟩ := mem_filter.mp he
      obtain ⟨he,gap⟩ := mem_filter.mp he
      rw [eq] at gap
      exact mem_filter.mpr ⟨(mem_product.mp he).2,gap⟩
    intro p hp q hq e
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) e
  have cost : (D+1)*A.card ≤ P.card^2 := by
    rw [card_eq_sum_card_fiberwise maps,mul_sum]
    exact (sum_le_sum each).trans_eq (by simp [sq])
  have rare : (D+1)*(comparisons U revSpin G).card ≤ P.card^3 :=
    (Nat.mul_le_mul_left _ upper).trans (by
      rw [← mul_assoc,show P.card^3 = P.card^2*P.card by ring]
      exact Nat.mul_le_mul_right _ cost)
  rw [add_mul,one_mul] at rare
  have ne : 0 < (comparisons U revSpin G).card := Nat.pos_of_mul_pos_left ((pow_pos hn 3).trans_le many)
  omega

theorem two_returns (C I : ℕ) (hi : 0 < I) :
    ∃ J n L : ℕ, ∀ K : Subfield ℝ, ∀ P U V : Finset (Plane K),
    n ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    U ⊆ P → V ⊆ P → Disjoint U V → P.card ≤ I*U.card → P.card ≤ I*V.card →
    ∀ X : Plane K → ℂ, ∀ r h : ℝ, 0 < r → 0 < h →
    Sparse P X r J → Sparse P X h L → (∀ p ∈ twinPairs U V, Close X r p) →
    ∃ p ∈ comparisons U revSpin ((twinPairs U V).image revSpin), h ≤ ‖X p.1.2-X p.1.1‖ := by
  let D := 2*(I^4*C)
  obtain ⟨J,n,test⟩ := cross_double C I (2*D)
  refine ⟨I*J,n+1,4*D^2+1,?_⟩
  intro K P U V hn hp hd hu hv dis su sv X r h hr hh sp sq same
  have high := test K P U V (by omega) hp hd hu hv dis su sv X r hr
    (sparse_subset hu su hi sp) (sparse_subset hv sv hi sp) same
  exact separated_return hp hu (by omega) hh sq (rev_return hp hu hv dis high)

#print axioms two_returns
end Erdos657.Geometry.Bands
