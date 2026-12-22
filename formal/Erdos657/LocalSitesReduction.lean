import Erdos657.LocalSites
import Erdos657.LocalSitesCost

/-!
# Two local hypotheses suffice for PlaceInput

The number of tested primes is unrestricted. Only the number of omitted
primes is bounded. We first fix that bound and only then choose the accuracy
of scalar concentration required to pay for all the omitted measurements.
-/

noncomputable section
namespace Erdos657.Lower.LocalSites

open Finset Erdos657.Shapes Erdos657.Reduction

variable {K : Subfield ℝ} {P : Finset (Plane K)}

private theorem edge_sum (P : Finset (Plane K)) (f : Plane K → ℝ) :
    (∑ t ∈ triples P, f (output t).1) = ((P.card-2 : ℕ) : ℝ) *
      ∑ xy ∈ P.offDiag, f (xy.2 - xy.1) := by
  have edges : P.offDiag = (P ×ˢ P).filter fun xy => xy.1 ≠ xy.2 := by
    ext xy
    simp only [mem_filter, mem_product, mem_offDiag, and_assoc]
  rw [sum_triples_erase, edges, sum_filter, sum_product, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have row : ∀ y ∈ P.erase x, (∑ _z ∈ (P.erase x).erase y, f (y-x)) =
      ((P.card-2 : ℕ) : ℝ) * f (y-x) := by
    intro y hy
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem hy, card_erase_of_mem hx, Nat.sub_sub]
  change (∑ y ∈ P.erase x, ∑ _z ∈ (P.erase x).erase y, f (y-x)) = _
  have he : P.erase x = P.filter (fun y => x ≠ y) := by
    ext y
    simp [ne_comm, and_comm]
  rw [sum_congr rfl row, ← mul_sum, he, sum_filter]

theorem edge_tail (P : Finset (Plane K)) (bad : Plane K → Prop) [DecidablePred bad]
    {q : ℕ} (h : (P.offDiag.filter fun xy => bad (xy.2 - xy.1)).card * q ≤ P.offDiag.card) :
    ((triples P).filter fun t => bad (output t).1).card * q ≤ (triples P).card := by
  have h₁ := edge_sum P (fun x => if bad x then 1 else 0)
  have h₂ := edge_sum P (fun _ => 1)
  simp only [sum_boole, sum_const, nsmul_eq_mul, mul_one] at h₁ h₂
  have he : (((triples P).filter fun t => bad (output t).1).card : ℝ) * q ≤
      ((triples P).card : ℝ) := by
    rw [h₁, h₂, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (Nat.cast_nonneg _)
  exact_mod_cast he

variable [NumberField (complexField K)]

def infiniteBin (σ : complexField K →+* ℂ) (x : Plane K) := ⌊Real.log ‖σ (complexCode x)‖⌋

def finiteBin (p : Prime K) (x : Plane K) := WithZero.log (radius p x)

def onEdge (f : Plane K → ℤ) (xy : Plane K × Plane K) := f (xy.2 - xy.1)

/-- One lower bound on the size of a frequent bin, uniform in the embedding
or the finite place, for each subcollection of at least the prescribed mass. -/
def Concentrated (P : Finset (Plane K)) (H J : ℕ) : Prop :=
  (∀ σ, Clumped P.offDiag (onEdge (infiniteBin σ)) H J) ∧
  ∀ p, Clumped P.offDiag (onEdge (finiteBin p)) H J

variable {M b r J : ℕ}

private abbrev Slot (A : Cover P M) := ↥A.omitted ⊕ (complexField K →+* ℂ)

private def profile (A : Cover P M) (x : Plane K) : Slot A → ℤ
  | .inl p => finiteBin p.val x
  | .inr σ => infiniteBin σ x

/-- The complete finite construction. The hypotheses do not mention prices,
prediction rules, joint entropy or the number of tested primes. -/
theorem Cover.readings (A : Cover P M) (hb : DegreeAtMost K b)
    (hr : A.omitted.card ≤ r) (h₂ : 2 ≤ P.card)
    (hlarge : (2 * (J+1)^(r + 2*b))^4000 ≤ P.card)
    (hc : Concentrated P (12000 * (r + 2*b + 1)) J) :
    ∃ D : Readings P M, ∀ x ∈ firstGaps P, ∀ y ∈ firstGaps P,
      D.aux x = D.aux y → D.detail x = D.detail y →
      (∀ p : Prime K, radius p x = radius p y) ∧
      ∀ σ : complexField K →+* ℂ, infiniteBin σ x = infiniteBin σ y := by
  classical
  have size : Fintype.card (Slot A) ≤ r + 2*b := by
    unfold Slot
    rw [Fintype.card_sum, Fintype.card_coe, NumberField.Embeddings.card]
    exact Nat.add_le_add hr (complexField_degree hb).2
  have one : ∀ i : Slot A, Clumped P.offDiag (fun xy => profile A (xy.2 - xy.1) i)
      (12000 * (r + 2*b + 1)) J := by
    rintro (p | σ)
    · exact hc.2 p.val
    · exact hc.1 σ
  obtain ⟨R,hR,htail⟩ := joint (T := P.offDiag) (fun xy => profile A (xy.2 - xy.1)) size one
  have gaps : (firstGaps P).card ≤ P.card ^ 2 := by
    refine card_image_le.trans ?_
    rw [offDiag_card, sq]
    exact Nat.sub_le _ _
  have bad := edge_tail P (fun x => profile A x ∉ R) htail
  obtain ⟨a,w,pos,budget,cheap,exact_aux⟩ :=
    cheap_aux (firstGaps P) (triples P) (fun t => (output t).1) (profile A) R
      (by positivity) h₂ hlarge gaps hR bad
  obtain ⟨D,decode⟩ := A.decoder
  refine ⟨⟨D,a,w,pos,budget,cheap⟩, ?_⟩
  intro x hx y hy ha hd
  have eq := exact_aux x hx y hy ha
  constructor
  · intro p
    by_cases hp : p ∈ A.omitted
    · have e : finiteBin p x = finiteBin p y := congrFun eq (.inl ⟨p,hp⟩)
      exact radius_of_test p hx hy (by unfold test; unfold finiteBin at e; rw [e])
    · refine decode x hx y hy ?_ p hp
      intro f hf
      exact congrFun (congrArg Prod.snd hd) ⟨f,hf⟩
  · exact fun σ => congrFun eq (.inr σ)

/-- Geometric covering requirement at finite places, with bounded omissions. -/
def CoverInput : Prop :=
  ∀ C b : ℕ, ∃ M r n₀ : ℕ, 0 < M ∧
    ∀ K : Subfield ℝ, ∀ hK : DegreeAtMost K b, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    let _ : NumberField (complexField K) := complexField_numberField hK
    ∃ A : Cover P M, A.omitted.card ≤ r

/-- Non-dispersion of a single bin on dense subcollections of ordered edges. -/
def ScalarInput : Prop :=
  ∀ C b H : ℕ, ∃ J n₀ : ℕ,
    ∀ K : Subfield ℝ, ∀ hK : DegreeAtMost K b, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    let _ : NumberField (complexField K) := complexField_numberField hK
    Concentrated P H J

theorem place_of_local (cover : CoverInput) (scalar : ScalarInput) : PlaceInput := by
  intro C b
  obtain ⟨M,r,n,hM,make⟩ := cover C b
  obtain ⟨J,m,bin⟩ := scalar C b (12000 * (r + 2*b + 1))
  refine ⟨M, n + m + 2 + (2 * (J+1)^(r + 2*b))^4000, hM, ?_⟩
  intro K hK P hn hp hd
  let _ : NumberField (complexField K) := complexField_numberField hK
  obtain ⟨A,hr⟩ := make K hK P (by omega) hp hd
  exact A.readings hK hr (by omega) (by omega) (bin K hK P (by omega) hp hd)

end Erdos657.Lower.LocalSites
