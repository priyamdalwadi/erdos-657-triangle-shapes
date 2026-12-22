import Erdos657.LocalSitesSparse

/-!
# A geometric estimate on small match sets suffices for both orders

The incidence hypothesis permits a single exceptional set of motions
for each configuration. After discarding it, any two small populations
of potential matches give few motions hitting both. There are no local
fields, embeddings or logarithmic scales in the hypothesis.
-/
noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)}
  {W J C H : ℕ} {E : Finset (Turn K)}

def pairedHits (U V : Finset (Plane K)) (E : Finset (Turn K))
    (A B : Finset (Plane K × Plane K)) :=
  (turns U V \ E).filter fun g =>
    (∃ p ∈ A, Hit g p.1 p.2) ∧ ∃ p ∈ B, Hit g p.2 p.1

def Incidence (P : Finset (Plane K)) (W J : ℕ) (E : Finset (Turn K)) : Prop :=
  ∀ U ⊆ P, ∀ V ⊆ P, (∀ x ∈ U, ∀ y ∈ V, x ≠ y) →
  ∀ A ⊆ U ×ˢ V, ∀ B ⊆ U ×ˢ V, J*(A.card+B.card) ≤ P.card^2 →
    W*(pairedHits U V E A B).card ≤ P.card * (A.card+B.card)

/-- Uniform two-match estimate with global deletion, at arbitrary resolution W. -/
def SmallIncidence : Prop :=
  ∀ C W : ℕ, ∃ J n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    ∃ E : Finset (Turn K), W * E.card ≤ P.card^3 ∧ Incidence P W J E

private theorem parts {α : Type*} (Z : Finset α) (f : α → ℤ) (R : Finset ℤ) :
    ∑ i ∈ R, (Z.filter fun p => f p = i).card ≤ Z.card := by
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_filter_le _ _

def layer (U V : Finset (Plane K)) (E : Finset (Turn K))
    (c : Plane K × Plane K → ℤ) (k : ℤ) :=
  let Z := U ×ˢ V
  (Z.image c).biUnion fun r => pairedHits U V E
    (Z.filter fun p => c p = r) (Z.filter fun p => c p - k = r)

theorem layer_count (h : Incidence P W J E) (hu : U ⊆ P) (hv : V ⊆ P)
    (hne : ∀ x ∈ U, ∀ y ∈ V, x ≠ y)
    (c : Plane K × Plane K → ℤ) (k : ℤ)
    (hc : ∀ r, 2*J*((U ×ˢ V).filter fun p => c p = r).card ≤ P.card^2) :
    W * (layer U V E c k).card ≤ 2 * P.card^3 := by
  let Z := U ×ˢ V
  let R := Z.image c
  let A := fun r => Z.filter fun p => c p = r
  let B := fun r => Z.filter fun p => c p - k = r
  have cap (r : ℤ) : J*((A r).card + (B r).card) ≤ P.card^2 := by
    have e : B r = A (r+k) := by
      ext p
      simp only [A,B,mem_filter,sub_eq_iff_eq_add]
    rw [e]
    have m (i : ℤ) : 2*J*(A i).card ≤ P.card^2 := hc i
    linarith only [m r,m (r+k)]
  have bound : Z.card ≤ P.card^2 := by
    rw [sq,← card_product]
    exact card_le_card (product_subset_product hu hv)
  calc
    _ ≤ W * ∑ i ∈ R, (pairedHits U V E (A i) (B i)).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ ∑ i ∈ R, P.card * ((A i).card + (B i).card) := by
      rw [mul_sum]
      exact sum_le_sum fun i _ =>
        h U hu V hv hne (A i) (filter_subset _ _) (B i) (filter_subset _ _) (cap i)
    _ ≤ P.card * (P.card^2 + P.card^2) := by
      rw [← mul_sum,sum_add_distrib]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add ((parts Z c R).trans bound)
        ((parts Z (fun p => c p - k) R).trans bound))
    _ = _ := by ring


theorem color_bound (h : Incidence P W J E) (hE : W * E.card ≤ P.card^3)
    (hu : U ⊆ P) (hv : V ⊆ P) (hne : ∀ x ∈ U, ∀ y ∈ V, x ≠ y)
    (c : Plane K × Plane K → ℤ)
    (hc : ∀ r, 2*J*((U ×ˢ V).filter fun p => c p = r).card ≤ P.card^2)
    (compat : ∀ p ∈ cycles U V, |c (p.2.1,p.1.2) - c (p.1.1,p.2.2)| ≤ 6) :
    W * (turns U V).card ≤ 27 * P.card^3 := by
  let R := Icc (-6 : ℤ) 6
  have hr : R.card = 13 := by unfold R; rw [Int.card_Icc]; decide
  have sub : turns U V ⊆ E ∪ R.biUnion (layer U V E c) := by
    intro g hg
    by_cases e : g ∈ E
    · exact mem_union_left _ e
    have he : g ∈ turns U V \ E := mem_sdiff.mpr ⟨hg,e⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hg
    have h' := compat p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hp).1
    obtain ⟨hx,hy⟩ := mem_product.mp h₁
    obtain ⟨hw,hz⟩ := mem_product.mp h₂
    let A := (p.1.1,p.2.2)
    let B := (p.2.1,p.1.2)
    have ha : A ∈ U ×ˢ V := mem_product.mpr ⟨hx,hz⟩
    have hb : B ∈ U ×ˢ V := mem_product.mpr ⟨hw,hy⟩
    obtain ⟨e₁,e₂⟩ := spin_hits p (hne _ hx _ hy)
    apply mem_union_right
    refine mem_biUnion.mpr ⟨c B - c A,mem_Icc.mpr (abs_le.mp h'),?_⟩
    refine mem_biUnion.mpr ⟨c A,mem_image_of_mem _ ha,mem_filter.mpr ⟨he,?_,?_⟩⟩
    · exact ⟨A,mem_filter.mpr ⟨ha,rfl⟩,e₁⟩
    · exact ⟨B,mem_filter.mpr ⟨hb,sub_sub_cancel _ _⟩,e₂⟩
  have total : W * (R.biUnion (layer U V E c)).card ≤ 13 * (2 * P.card^3) := by
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    exact (sum_le_sum (fun k (_ : k ∈ R) => layer_count h hu hv hne c k hc)).trans
      (by rw [sum_const,smul_eq_mul,hr])
  have f := Nat.mul_le_mul_left W ((card_le_card sub).trans (card_union_le _ _))
  rw [mul_add] at f
  linarith only [f,total,hE]

def band (a b : Plane K → ℤ) (p : Plane K × Plane K) := a p.1 - b p.2

theorem band_cap {a b : Plane K → ℤ} (hv : V ⊆ P)
    (hh : ∀ z : ℤ, (U.filter fun x => a x = z).card * (2*J) < P.card)
    (r : ℤ) : 2*J*((U ×ˢ V).filter fun p => band a b p = r).card ≤ P.card^2 := by
  let A := (U ×ˢ V).filter fun p => band a b p = r
  have ht : Set.MapsTo Prod.snd (A : Set (Plane K × Plane K)) V :=
    fun _ he => (mem_product.mp (mem_filter.mp he).1).2
  rw [card_eq_sum_card_fiberwise ht,mul_sum]
  calc
    _ ≤ ∑ _z ∈ V, P.card := by
      refine sum_le_sum fun z _ => ?_
      rw [mul_comm]
      refine le_trans (Nat.mul_le_mul_right _ ?_) (hh (r+b z)).le
      apply card_le_card_of_injOn Prod.fst
      · intro p hp
        obtain ⟨h,e⟩ := mem_filter.mp hp
        obtain ⟨h',g⟩ := mem_filter.mp h
        unfold band at g
        rw [e] at g
        exact mem_filter.mpr ⟨(mem_product.mp h').1,sub_eq_iff_eq_add.mp g⟩
      exact fun _ h₁ _ h₂ e =>
        Prod.ext e ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm)
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul,sq]
      exact Nat.mul_le_mul_right _ (card_le_card hv)

theorem band_compat {k l : Plane K} {F G : Plane K → Plane K → ℤ}
    (s : Scale F) (t : Scale G) (h : Coupled P F G)
    (hu : U ⊆ P) (hv : V ⊆ P) (ku : k ∉ U) (kv : k ∉ V) (lu : l ∉ U) (lv : l ∉ V)
    (a : Above (fun x => F x k) U V) (b : Above (fun x => G x l) V U) :
    ∀ p ∈ cycles U V, |band (fun x => F x k) (fun x => G x l) (p.2.1,p.1.2) -
      band (fun x => F x k) (fun x => G x l) (p.1.1,p.2.2)| ≤ 6 := by
  obtain ⟨q,hq⟩ := h
  have term (e : Plane K × Plane K) (he : e ∈ U ×ˢ V) :
      |q (len e) - (F e.1 k + G e.2 l)| ≤ 3 := by
    obtain ⟨hx,hy⟩ := mem_product.mp he
    have aa : F e.2 k + 2 < F e.1 k := a _ hx _ hy
    have hxy : e.1 ≠ e.2 := by intro H; rw [H] at aa; omega
    have hc := hq _ (hu hx) _ (hv hy) hxy
    have h₁ := s.dominant (ne_of_mem_of_not_mem hx ku) (ne_of_mem_of_not_mem hy kv) aa
    have h₂ := t.dominant (ne_of_mem_of_not_mem hy lv) (ne_of_mem_of_not_mem hx lu) (b _ hy _ hx)
    rw [t.symm e.2 e.1] at h₂
    unfold len
    simp only [abs_le] at hc h₁ h₂ ⊢
    omega
  intro p hp
  obtain ⟨hprod,e⟩ := mem_filter.mp hp
  have one := term _ (mem_product.mp hprod).1
  have two := term _ (mem_product.mp hprod).2
  rw [e] at one
  simp only [band,abs_le] at one two ⊢
  omega


def resolution (C H : ℕ) := 27 * (4 * cost C H * (16 * cost C H)^2)

theorem head_le (U V : Finset (Plane K)) (N : ℕ) :
    headCount U V N ≤ ((turns U V).card : ℝ) * (N : ℝ)^2 := by
  unfold headCount
  have hr := card_filter_le (s := turns U V)
    (p := fun g => (links U V g).card + (links V U g).card ≤ N)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (sq_nonneg _))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun g hg => ?_
  have e := (mem_filter.mp hg).2
  rw [sq]
  exact_mod_cast Nat.mul_le_mul (show (links U V g).card ≤ N by omega)
    (show (links V U g).card ≤ N by omega)

theorem head_of_incidence {F G : Plane K → Plane K → ℤ}
    (s : Scale F) (t : Scale G) (hc : Coupled P F G)
    (he : resolution C H * E.card ≤ P.card^3)
    (h : Incidence P (resolution C H) J E) : headSparse P F G C H (2*J) := by
  intro k _ l _ U hu V hv ku kv lu lv _ _ a b hh
  have hn (x) (hx : x ∈ U) (y) (hy : y ∈ V) : x ≠ y := by
    have e : F y k + 2 < F x k := a x hx y hy
    rintro rfl
    omega
  have hc' := color_bound h he hu hv hn (band (fun x => F x k) (fun x => G x l))
    (band_cap hv hh) (band_compat s t hc hu hv ku kv lu lv a b)
  have estimate : (resolution C H : ℝ) * (turns U V).card ≤ 27 * (P.card : ℝ)^3 := by
    exact_mod_cast hc'
  unfold resolution at estimate
  push_cast at estimate
  refine (mul_le_mul_of_nonneg_left (head_le U V _) (by positivity :
    (0 : ℝ) ≤ 4 * cost C H)).trans ?_
  push_cast
  linarith only [estimate]

theorem sparse_of_incidence (inc : SmallIncidence) : SparseInput := by
  intro C _ H
  obtain ⟨J,n,h⟩ := inc C (resolution C H)
  refine ⟨2*J,n,?_⟩
  intro K hK P hn hp hd
  let _ : NumberField (complexField K) := complexField_numberField hK
  obtain ⟨E,he,hi⟩ := h K P hn hp hd
  exact ⟨fun σ => head_of_incidence (scale_infinite σ)
     (secondary_scale (f := infiniteBin σ) (scale_infinite σ))
     (coupled_infinite σ) he hi,
    fun p => head_of_incidence (scale_finite p)
     (secondary_scale (f := finiteBin p) (scale_finite p))
     (coupled_finite p) he hi⟩

theorem place_of_incidence (high : HighCoverInput) (inc : SmallIncidence) : PlaceInput :=
  place_of_sparse high (sparse_of_incidence inc)

end Erdos657.Lower.LocalSites
