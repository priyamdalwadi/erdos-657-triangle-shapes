import GridRange
import GridExtract

/-!
# A graph on one horizontal partition

Use local population to separate the reversing motions into disjoint
bands. A motion with even smaller reach is charged to its source pair.
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {G F : Finset (Turn K)}
  {α β J : Type} {I : Finset J} {k ε L : ℝ}
  {q : J → Plane K → α} {r : Plane K → β}

set_option maxHeartbeats 700000 in
theorem rank_capture (hp : Proper P) (hn : 0 < P.card)
    (unit : ∀ g ∈ G, ‖(g.1 : ℂ)‖ = 1) (hk : 0 < k)
    (big : ∀ g ∈ G, k+1 ≤ ((sites P id g).card : ℝ))
    (unit' : ∀ g ∈ F, ‖(g.1 : ℂ)‖ = 1)
    (big' : ∀ g ∈ F, k+1 ≤ ((sites P mirror g).card : ℝ))
    (hi : I.Nonempty) (lo top : J → ℕ)
    (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → top i ≤ lo j ∨ top j ≤ lo i)
    (refine_all : ∀ i ∈ I, Refines P (q i) r)
    (X : Plane K → ℂ) (A : Plane K → Plane K → Prop)
    (E : Finset (Quad K)) (ex : E ⊆ cycles P P) (he : 0 ≤ ε)
    (rare : ∀ i ∈ I, ((E.card : ℝ) + lo i * (P.card : ℝ)^2) *
      (P.image (q i)).card ≤ ε^2 * (P.card : ℝ)^3)
    (locality : ∀ i ∈ I, ∀ x ∈ P, ∀ y ∈ P, q i x = q i y →
      (popBall P X x (2*L*‖X y-X x‖)).card ≤ top i)
    (stretch : ∀ p ∈ comparisons P spin G, p ∉ E → ¬ A p.1.1 p.1.2 →
      revSpin p ∈ F ∧ ∀ u ∈ sites P mirror (revSpin p), ∀ v ∈ sites P mirror (revSpin p),
        ‖X v-X u‖ ≤ L * ‖X p.1.2-X p.1.1‖)
    (many : 4 * ε * (P.card : ℝ)^3 ≤ ∑ g ∈ G, ((sites P id g).card : ℝ)^2)
    (fine : ∀ i ∈ I, (P.image (q i)).card / k ≤ ε)
    (bands : 1 + (P.image r).card / k ≤ (I.card : ℝ) * ε) :
    ∃ i ∈ I, ∃ o : α → Plane K, (∀ a ∈ P.image (q i), o a ∈ cell P (q i) a) ∧
      ε * P.card ≤ ((patch P (q i) A o).card : ℝ) := by
  let t (g : Turn K) := reach P X (sites P mirror g)
  let B i := F.filter fun g => lo i < t g ∧ t g ≤ top i
  let H i := (cycles P P).filter fun p => rank P X p.1.1 p.1.2 ≤ lo i
  have disj : Set.PairwiseDisjoint (I : Set J) B := by
    intro i hi j hj ne
    refine disjoint_left.mpr fun g h h' => ?_
    obtain ⟨_,l,u⟩ := mem_filter.mp h
    obtain ⟨_,l',u'⟩ := mem_filter.mp h'
    rcases sep i hi j hj ne with e|e
    · exact l'.not_ge (u.trans e)
    · exact l.not_ge (u'.trans e)
  refine graph_capture hp hn unit hk big unit' big' hi
    (fun _ _ => filter_subset _ _) disj refine_all A (fun i => E ∪ H i)
    (fun _ _ => union_subset ex (filter_subset _ _)) he ?_ ?_ many fine bands
  · intro i h
    refine le_trans ?_ (rare i h)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (card_union_le E (H i)).trans (Nat.add_le_add le_rfl (small_rank hp X (lo i)))
  intro i h p hs same
  by_cases e : p ∈ E
  · exact Or.inr (Or.inr (mem_union_left _ e))
  by_cases a : A p.1.1 p.1.2
  · exact Or.inl a
  obtain ⟨hf,hd⟩ := stretch p hs e a
  obtain ⟨hc,ne,_⟩ := mem_filter.mp hs
  obtain ⟨hx,hy,_⟩ := comparison_sites reverse_action hc ne
  obtain ⟨hl,hu⟩ := reach_bound hx hy hd (locality i h _ (sites_sub _ _ _ hx)
    _ (sites_sub _ _ _ hy) same)
  rcases lt_or_ge (lo i) (t (revSpin p)) with yes|no
  · exact Or.inr (Or.inl (mem_filter.mpr ⟨hf,yes,hu⟩))
  exact Or.inr (Or.inr (mem_union_right _ (mem_filter.mpr ⟨hc,hl.trans no⟩)))

#print axioms rank_capture
end Erdos657.Geometry.Grid
