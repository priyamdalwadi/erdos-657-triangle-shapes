import Erdos657.Records
import Erdos657.Costs

/-!
# Direction recovery from explicit finite data

An arbitrary finite list of tests is allowed, with up to one failure per
2000 extensions at each test outside a small set of first sites.
-/

noncomputable section
namespace Erdos657.Lower
open Real Finset Erdos657.Shapes Erdos657.Tests Erdos657.Reduction

namespace Observations
variable {K : Subfield ℝ} {P E : Finset (Plane K)} {L : Type} (D : Observations P L)

def failure (x y z : Plane K) :=
  D.bad (D.tag (x,y,z)) (label (output (x,y,z)))

def Rare (E : Finset (Plane K)) : Prop :=
  ∀ x ∈ P, x ∉ E → ∀ y ∈ P, x ≠ y → ∀ f ∈ D.tests,
    (((P.erase x).erase y).filter fun z => D.failure x y z f).card * 2000 ≤
      ((P.erase x).erase y).card

theorem pool_log {x} (hx : x ∈ firstGaps P) :
    log (D.pool (Heron.sq x) (D.aux x)).card ≤ 2 * log P.card := by
  have ht : (0 : ℝ) < (D.pool (Heron.sq x) (D.aux x)).card :=
    by exact_mod_cast card_pos.mpr ⟨x,D.mem_pool hx⟩
  have h1 : (D.pool (Heron.sq x) (D.aux x)).card ≤ (firstGaps P).card :=
    card_le_card (filter_subset _ _)
  have h2 : (firstGaps P).card ≤ P.offDiag.card := card_image_le
  have h3 : P.offDiag.card ≤ P.card ^ 2 := by
    rw [offDiag_card, pow_two]
    exact Nat.sub_le _ _
  have h := log_le_log ht (show ((D.pool (Heron.sq x) (D.aux x)).card : ℝ) ≤ (P.card : ℝ) ^ 2 by
    exact_mod_cast (h1.trans (h2.trans h3)))
  rw [log_pow] at h
  norm_num at h
  exact h

theorem row_cost (hr : D.Rare E) {x y : Plane K} (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) :
    (∑ z ∈ (P.erase x).erase y,
        -log (D.code.q (D.code.tag (x,y,z)) (output (x,y,z)))) ≤
      ((P.erase x).erase y).card * (D.price (y - x) +
        (if x ∈ E then 2 * log P.card else log P.card / 1000)) := by
  let Z := (P.erase x).erase y
  let m : ℝ := Z.card
  let M : ℝ := if x ∈ E then m else m / 2000
  have hm : 0 ≤ M := by unfold M m; split <;> positivity
  have hb : ∀ f ∈ D.tests, ((Z.filter fun z => D.failure x y z f).card : ℝ) ≤ M := by
    intro f hf
    unfold M m
    split
    · exact_mod_cast card_filter_le _ _
    · rename_i hn
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2000)).mpr
      exact_mod_cast hr x hx hn y hy hxy f hf
  have hg := gap_mem hx hy hxy
  let S := D.pool (Heron.sq (y-x)) (D.aux (y-x))
  have hh := total_loss S (D.mem_pool hg) D.tests Z (D.failure x y) hb
  have hcard : (lastCell S (y-x) D.tests).card = 1 := D.final_card hg
  rw [hcard, Nat.cast_one, log_one, mul_zero, add_zero] at hh
  have ht := hh.trans (mul_le_mul_of_nonneg_left (D.pool_log hg) hm)
  calc
    _ = ∑ z ∈ Z, (D.price (y-x) + loss S (D.failure x y z) (y-x) D.tests) := by
      refine sum_congr rfl fun z hz => ?_
      obtain ⟨hzy,hz⟩ := mem_erase.mp hz
      obtain ⟨hzx,hz⟩ := mem_erase.mp hz
      have h : (x,y,z) ∈ triples P :=
        mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_product.mpr ⟨hy,hz⟩⟩,hxy,hzx.symm,hzy.symm⟩
      exact D.code_cost h
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_add]
      apply add_le_add le_rfl
      refine ht.trans_eq ?_
      unfold M m Z
      split <;> ring

theorem cost (hn : 6 ≤ P.card) (hsub : E ⊆ P) (hsmall : E.card * 10000 ≤ P.card)
    (hprice : (∑ t ∈ triples P, D.price (output t).1) ≤ (triples P).card * (log P.card / 1000))
    (hr : D.Rare E) : D.code.cost ≤ log P.card / 200 :=
  average_triple_cost (fun t => -log (D.code.q (D.code.tag t) (output t))) D.price
    hn hsub hsmall hprice fun _ hx _ hy hxy => D.row_cost hr hx hy hxy

end Observations

/-- Records containing all omitted information and enough successful place tests.
No assertion here that the observations exist for arbitrary configurations. -/
def RecordInput : Prop :=
  ∀ C b : ℕ, ∃ M n₀ : ℕ, 0 < M ∧
    ∀ K : Subfield ℝ, DegreeAtMost K b → ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    ∃ (D : Observations P (Fin M × Fin M)) (E : Finset (Plane K)),
      E ⊆ P ∧ E.card * 10000 ≤ P.card ∧
      (∑ t ∈ triples P, D.price (output t).1) ≤ (triples P).card * (log P.card / 1000) ∧ D.Rare E

theorem recovery_of_records (h : RecordInput) : RecoveryInput := by
  apply recovery_of_labels
  intro C b
  obtain ⟨M,n,hM,hr⟩ := h C b
  refine ⟨M,n+6,hM,?_⟩
  intro K hK P hn hp hd
  obtain ⟨D,E,he,hs,ha,hb⟩ := hr K hK P (by omega) hp hd
  exact ⟨D.code,D.cost (by omega) he hs ha hb⟩

end Erdos657.Lower
