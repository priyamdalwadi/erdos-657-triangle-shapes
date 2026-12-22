import Erdos657.Recovery

/-!
# From a decoder on a single edge to a decoder on a triangle

A site label belongs to one point. For each record the decoder sees only
the two labels and the squared length of the second edge. Its answer is
either a correct record or a detected failure. The number of failed sites
is measured separately for each fixed first site and each fixed record.
-/

noncomputable section
namespace Erdos657.Lower
open Real Finset Erdos657.Shapes Erdos657.Reduction

variable {K : Subfield ℝ} {P : Finset (Plane K)} {M : ℕ}

def cmul (a b : Plane K) : Plane K :=
  (a.1*b.1 - a.2*b.2, a.1*b.2 + a.2*b.1)

theorem shape_cross {v w x y : Plane K} (hw : Heron.sq w ≠ 0) (hy : Heron.sq y ≠ 0)
    (hs : Heron.shape v w = Heron.shape x y) :
    cmul v y = cmul x w := by
  have h₁ : cmul (Heron.ratio v w) w = v := Heron.ratio_mul v w hw
  have h₂ : cmul (Heron.ratio x y) y = x := Heron.ratio_mul x y hy
  rw [Heron.ratio_eq_of_shape_eq hs] at h₁
  have h (a b c : Plane K) : cmul (cmul a b) c = cmul (cmul a c) b := by
    apply Prod.ext <;> simp only [cmul] <;> ring
  exact (congrArg (fun z => cmul z y) h₁.symm).trans
    ((h _ _ _).trans (congrArg (fun z => cmul z w) h₂))

theorem gap_nonzero {x} (h : x ∈ firstGaps P) : Heron.sq x ≠ 0 := by
  obtain ⟨⟨u,v⟩, hv, rfl⟩ := mem_image.mp h
  change Heron.sq (v-u) ≠ 0
  unfold Heron.sq
  intro he
  have ha := sq_nonneg (v-u).1
  have hb := sq_nonneg (v-u).2
  have h₁ : (v-u).1 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h₂ : (v-u).2 = 0 := sq_eq_zero_iff.mp (by linarith)
  exact (mem_offDiag.mp hv).2.2 (sub_eq_zero.mp (Prod.ext h₁ h₂)).symm

/-- Additive valuations shifted by a fixed offset obey this identity. -/
def OnProducts (P : Finset (Plane K)) (f : Plane K → ℕ) :=
  ∀ a ∈ firstGaps P, ∀ b ∈ firstGaps P, ∀ c ∈ firstGaps P, ∀ d ∈ firstGaps P,
    cmul a b = cmul c d → f a + f b = f c + f d

structure SiteTests (P : Finset (Plane K)) (M : ℕ) where
  mark : Plane K → Fin M
  exc : Finset (Plane K)
  sub : exc ⊆ P
  small : exc.card * 10000 ≤ P.card
  tests : List (Plane K → ℕ)
  products : ∀ f ∈ tests, OnProducts P f
  read : Fin M → Fin M → K → (Plane K → ℕ) → Option ℕ
  honest : ∀ x ∈ P, ∀ z ∈ P, x ≠ z → ∀ f ∈ tests, ∀ j,
    read (mark x) (mark z) (Heron.sq (z-x)) f = some j → f (z-x) = j
  failures : ∀ x ∈ P, x ∉ exc → ∀ f ∈ tests,
    (P.filter fun z => (read (mark x) (mark z) (Heron.sq (z-x)) f).isNone).card * 4000 ≤ P.card

structure SiteData (P : Finset (Plane K)) (M : ℕ) extends SiteTests P M where
  aux : Plane K → ℕ
  weight : ℕ → ℝ
  pos : ∀ j ∈ (firstGaps P).image aux, 0 < weight j
  budget : ∑ j ∈ (firstGaps P).image aux, weight j ≤ 1
  cheap : (∑ t ∈ triples P, -log (weight (aux (output t).1))) ≤
    (triples P).card * (log P.card / 1000)
  separate : ∀ x ∈ firstGaps P, ∀ y ∈ firstGaps P, Heron.sq x = Heron.sq y → aux x = aux y →
    (∀ f ∈ tests, f x = f y) → x = y

namespace SiteData

variable (A : SiteData P M)
def tag (t : Tri K) := (A.mark t.1, A.mark t.2.2)
def bad (l : Fin M × Fin M) (s : Stamp K) (f : Plane K → ℕ) :=
  (A.read l.1 l.2 s.2.1 f).isNone

theorem second {t : Tri K} (ht : t ∈ triples P) :
    (output t).2 ∈ firstGaps P := by
  obtain ⟨hm,hn⟩ := mem_filter.mp ht
  exact gap_mem (mem_product.mp hm).1 (mem_product.mp (mem_product.mp hm).2).2 hn.2.1

theorem honest_read {t : Tri K} (ht : t ∈ triples P) {f} (hf : f ∈ A.tests) {j}
    (h : A.read (A.tag t).1 (A.tag t).2 (label (output t)).2.1 f = some j) :
    f (output t).2 = j := by
  obtain ⟨hm,hn⟩ := mem_filter.mp ht
  exact A.honest _ (mem_product.mp hm).1 _ (mem_product.mp (mem_product.mp hm).2).2
    hn.2.1 f hf j h

def observe : Observations P (Fin M × Fin M) where
  tag := A.tag
  aux := A.aux
  weight := A.weight
  pos := A.pos
  budget := A.budget
  tests := A.tests
  bad := A.bad
  separate := A.separate
  known := by
    intro t ht u hu htag hs f hf hb
    have h₂ := second ht
    have h₂' := second hu
    have cross := shape_cross (gap_nonzero h₂) (gap_nonzero h₂') hs
    have he := A.products _ hf _ (gap_output (mem_image_of_mem output ht)) _ h₂'
      _ (gap_output (mem_image_of_mem output hu)) _ h₂ cross
    unfold bad at hb
    cases h : A.read (A.tag t).1 (A.tag t).2 (label (output t)).2.1 f with
    | none => simp [h] at hb
    | some j =>
      have h₁ := A.honest_read ht hf h
      rw [htag,hs] at h
      have h₂ := A.honest_read hu hf h
      rw [h₁,h₂] at he
      exact Nat.add_right_cancel he

set_option maxRecDepth 16000 in
private theorem rare_arithmetic (a b c n : ℕ) (h₁ : a ≤ b) (h₂ : b * 4000 ≤ n)
    (h₃ : 6 ≤ n) (h₄ : c = n - 2) : a * 2000 ≤ c := by omega

theorem rare (hn : 6 ≤ P.card) : A.observe.Rare A.exc := by
  intro x hx hbad y hy hxy f hf
  have hs := A.failures _ hx hbad f hf
  have ht : ((P.erase x).erase y).card = P.card - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm,hy⟩), card_erase_of_mem hx, Nat.sub_sub]
  have hsub : (P.erase x).erase y ⊆ P := (erase_subset _ _).trans (erase_subset _ _)
  have hle := card_le_card (filter_subset_filter
    (fun z => (A.read (A.mark x) (A.mark z) (Heron.sq (z-x)) f).isNone = true) hsub)
  change (((P.erase x).erase y).filter fun z =>
      (A.read (A.mark x) (A.mark z) (Heron.sq (z-x)) f).isNone).card * 2000 ≤ _
  exact rare_arithmetic _ _ _ _ hle hs hn ht

end SiteData

def SiteInput : Prop :=
  ∀ C b : ℕ, ∃ M n₀ : ℕ, 0 < M ∧
    ∀ K : Subfield ℝ, DegreeAtMost K b → ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card → Nonempty (SiteData P M)

theorem records_of_sites (h : SiteInput) : RecordInput := by
  intro C b
  obtain ⟨M,n,hM,hr⟩ := h C b
  refine ⟨M,n+6,hM,?_⟩
  intro K hK P hn hp hd
  obtain ⟨A⟩ := hr K hK P (by omega) hp hd
  exact ⟨A.observe,A.exc,A.sub,A.small,A.cheap,A.rare (by omega)⟩

end Erdos657.Lower
