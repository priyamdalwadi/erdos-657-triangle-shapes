import RevBound

/-!
# Colored incidence bounds with bounded comparison multiplicity

Choose a common cleanup before the coloring is known. Clean matches
are summed by color, and each discarded pair is charged only once per
slot in the whole comparison set.
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Nr Nr.Sw Nr.Sw.Mt Nr.Dv Nr.DG Nr.Cr Nr.Cr.Tr
open Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {K : Subfield ℝ} {P : Finset (Plane K)} {S : Finset (Quad K)}

private theorem image_split (hp : Proper P) (hs : S ⊆ cycles P P)
    (rot : Quad K → Turn K) (E : Finset (ℂ × ℂ)) :
    (S.image rot).card ≤ ((surviving S E).image rot).card + 2 * (E.card * P.card) := by
  let T := surviving S E
  have hT : T ⊆ S := filter_subset _ _
  have he : (S \ T).card ≤ 2 * (E.card * P.card) := by
    have hc := card_sdiff_add_card_eq_card hT
    have h : S.card ≤ T.card + 2 * (E.card * P.card) := survive_cost hp hs E
    omega
  have cov : S.image rot ⊆ T.image rot ∪ (S \ T).image rot := by
    intro g hg
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hg
    by_cases h : p ∈ T
    · exact mem_union_left _ (mem_image_of_mem _ h)
    exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hp,h⟩))
  exact (card_le_card cov).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl (card_image_le.trans he)))

private theorem scale_marked {n k : ℕ} (hk : 0 < k) (hn : 3*k ≤ n) :
    ∃ m : ℕ, 3 ≤ m ∧ n ≤ k*m ∧ k*m ≤ 2*n := by
  have h := (Nat.le_div_iff_mul_le hk).mpr hn
  have h' := Nat.mod_add_div n k
  have h'' := Nat.mod_lt n hk
  exact ⟨n / k + 1,by omega, by rw [mul_add,mul_one]; omega,
    by rw [mul_add,mul_one]; omega⟩

theorem marked_charts_image (C W : ℕ) :
    ∃ J n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
      n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
      ∀ rot : Quad K → Turn K, MotionChart P rot →
      ∀ L ⊆ P ×ˢ P, ∀ (F : Type) (c : Plane K × Plane K → F),
      (∀ r, J * (L.filter fun p => c p = r).card ≤ P.card^2) →
      ∀ S ⊆ cycles P P, Matches S L →
      (∀ p ∈ S, c (p.1.1,p.2.2) = c (p.1.2,p.2.1)) →
      W * (S.image rot).card ≤ P.card^3 := by
  let k := 16*1016868*(W+1)
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨n₀,hclean⟩ := Filter.eventually_atTop.1 (eventual_clean (C+1) (4*W) k hk)
  refine ⟨k^2,max n₀ (3*k),?_⟩
  intro K P hn hp hd rot chart L sub F c small S hs h same
  obtain ⟨hn₀,hk'⟩ := max_le_iff.mp hn
  obtain ⟨D,data⟩ := pop_data hp hd (by omega)
  obtain ⟨m,hm,hl,hh⟩ := scale_marked hk hk'
  obtain ⟨hr,ht,he⟩ := hclean P.card hn₀ _ _ data m hl
  let E := omitted (pop P) m
  let T := surviving S E
  have ts : T ⊆ S := filter_subset _ _
  have tc : T ⊆ surviving (cycles P P) E := filter_subset_filter _ hs
  have size (r : F) : (L.filter fun p => c p = r).card ≤ (2*m)^2 := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hk 2)
    refine (small r).trans ((Nat.pow_le_pow_left hl 2).trans ?_)
    rw [mul_pow k]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have good := chart.by_color data hr ht hm sub c size tc
    (fun p hp => h p (ts hp)) (fun p hp => same p (ts hp))
  have bound : 2*W * (T.image rot).card ≤ P.card^3 := by
    have hw : 8*1016868*W*m ≤ P.card := by
      have fac : 16*1016868*W ≤ k := by unfold k; omega
      have top := (Nat.mul_le_mul_right m fac).trans hh
      linarith only [top]
    have hL : L.card ≤ P.card^2 := by
      simpa only [card_product,sq] using card_le_card sub
    calc
      _ ≤ 2*W * (2*1016868*L.card*(2*m)) := Nat.mul_le_mul_left _ good
      _ = 8*1016868*W*m * L.card := by ring
      _ ≤ P.card * P.card^2 := Nat.mul_le_mul hw hL
      _ = _ := by ring
  have loss : 2*W * (2 * (E.card * P.card)) ≤ P.card^3 := by
    calc
      _ = 4*W*E.card * P.card := by ring
      _ ≤ P.card^2 * P.card := Nat.mul_le_mul_right _ he
      _ = _ := by ring
  have images : W * (S.image rot).card ≤ P.card^3 := by
    have split := Nat.mul_le_mul_left (2*W) (image_split hp hs rot E)
    change 2*W * (S.image rot).card ≤ 2*W * ((T.image rot).card + 2 * (E.card * P.card)) at split
    linarith only [split, bound, loss]
  exact images

theorem marked_charts (C W : ℕ) :
    ∃ J n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
      n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
      ∀ rot : Quad K → Turn K, MotionChart P rot →
      ∀ L ⊆ P ×ˢ P, ∀ (F : Type) (c : Plane K × Plane K → F),
      (∀ r, J * (L.filter fun p => c p = r).card ≤ P.card^2) →
      ∀ S ⊆ cycles P P, Matches S L →
      (∀ p ∈ S, c (p.1.1,p.2.2) = c (p.1.2,p.2.1)) →
      ∀ H : ℕ, (∀ g : Turn K, (S.filter fun p => rot p = g).card ≤ H) →
      W*S.card ≤ H*P.card^3 := by
  obtain ⟨J,n₀,h⟩ := marked_charts_image C W
  refine ⟨J,n₀,?_⟩
  intro K P hn hp hd rot chart L sub F c small S hs hL same H mult
  have images := h K P hn hp hd rot chart L sub F c small S hs hL same
  have cap : S.card ≤ H * (S.image rot).card := by
    have map : Set.MapsTo rot (S : Set (Quad K)) (S.image rot) :=
      fun _ hp => mem_image_of_mem _ hp
    rw [card_eq_sum_card_fiberwise map,mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun g _ => mult g
  refine (Nat.mul_le_mul_left W cap).trans ?_
  rw [mul_left_comm W H]
  exact Nat.mul_le_mul_left _ images

theorem marked (C W : ℕ) :
    ∃ J n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
      n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
      ∀ L ⊆ P ×ˢ P, ∀ (F : Type) (c : Plane K × Plane K → F),
      (∀ r, J * (L.filter fun p => c p = r).card ≤ P.card^2) →
      ∀ S ⊆ cycles P P, Matches S L →
      (∀ p ∈ S, c (p.1.1,p.2.2) = c (p.1.2,p.2.1)) →
      ∀ H : ℕ, (∀ g : Turn K, (S.filter fun p => spin p = g).card ≤ H) →
      W*S.card ≤ H*P.card^3 := by
  obtain ⟨J,n₀,h⟩ := marked_charts C W
  exact ⟨J,n₀,fun K P hn hp hd => h K P hn hp hd spin (direct_chart P)⟩

#print axioms marked

theorem rev_marked (C W : ℕ) :
    ∃ J n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
      n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
      ∀ L ⊆ P ×ˢ P, ∀ (F : Type) (c : Plane K × Plane K → F),
      (∀ r, J * (L.filter fun p => c p = r).card ≤ P.card^2) →
      ∀ S ⊆ cycles P P, Matches S L →
      (∀ p ∈ S, c (p.1.1,p.2.2) = c (p.1.2,p.2.1)) →
      ∀ H : ℕ, (∀ g : Turn K, (S.filter fun p => revSpin p = g).card ≤ H) →
      W*S.card ≤ H*P.card^3 := by
  obtain ⟨J,n₀,h⟩ := marked_charts C W
  exact ⟨J,n₀,fun K P hn hp hd => h K P hn hp hd revSpin (reverse_chart P)⟩

#print axioms rev_marked

theorem marked_image (C W : ℕ) :
    ∃ J n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
      n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
      ∀ L ⊆ P ×ˢ P, ∀ (F : Type) (c : Plane K × Plane K → F),
      (∀ r, J * (L.filter fun p => c p = r).card ≤ P.card^2) →
      ∀ S ⊆ cycles P P, Matches S L →
      (∀ p ∈ S, c (p.1.1,p.2.2) = c (p.1.2,p.2.1)) →
      W * (S.image spin).card ≤ P.card^3 := by
  obtain ⟨J,n₀,h⟩ := marked_charts_image C W
  exact ⟨J,n₀,fun K P hn hp hd => h K P hn hp hd spin (direct_chart P)⟩

#print axioms marked_image

theorem rev_marked_image (C W : ℕ) :
    ∃ J n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
      n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
      ∀ L ⊆ P ×ˢ P, ∀ (F : Type) (c : Plane K × Plane K → F),
      (∀ r, J * (L.filter fun p => c p = r).card ≤ P.card^2) →
      ∀ S ⊆ cycles P P, Matches S L →
      (∀ p ∈ S, c (p.1.1,p.2.2) = c (p.1.2,p.2.1)) →
      W * (S.image revSpin).card ≤ P.card^3 := by
  obtain ⟨J,n₀,h⟩ := marked_charts_image C W
  exact ⟨J,n₀,fun K P hn hp hd => h K P hn hp hd revSpin (reverse_chart P)⟩

#print axioms rev_marked_image

end Erdos657.Geometry
