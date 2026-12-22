import Erdos657.Sites

/-! Paying for the residual ambiguity of the arithmetic records. -/

noncomputable section
namespace Erdos657.Lower
open Real Finset Erdos657.Shapes Erdos657.Reduction

section Index
variable {α β : Type*}

private theorem numbering (T : Finset α) :
    ∃ f : α → ℕ, (∀ x ∈ T, f x < T.card) ∧ Set.InjOn f T := by
  classical
  let e := Fintype.equivFin ↥T
  let f (x : α) := if hx : x ∈ T then (e ⟨x,hx⟩).val else 0
  refine ⟨f,?_,?_⟩
  · intro x hx
    simpa only [f, dif_pos hx, Fintype.card_coe] using (e ⟨x,hx⟩).isLt
  · intro x hx y hy he
    change x ∈ T at hx
    change y ∈ T at hy
    simp only [f,dif_pos hx,dif_pos hy] at he
    exact congrArg Subtype.val (e.injective (Fin.ext he))

open scoped Classical in
theorem add_index [DecidableEq β] (S : Finset α) (aux : α → ℕ) (detail : α → β) (w : ℕ → ℝ)
    (pos : ∀ j ∈ S.image aux, 0 < w j) (budget : ∑ j ∈ S.image aux, w j ≤ 1)
    {B : ℕ} (hb : 0 < B)
    (bound : ∀ x ∈ S, (S.filter (fun y => aux y = aux x ∧ detail y = detail x)).card ≤ B) :
    ∃ (a : α → ℕ) (p : ℕ → ℝ),
      (∀ j ∈ S.image a, 0 < p j) ∧ (∑ j ∈ S.image a, p j ≤ 1) ∧
      (∀ x ∈ S, -log (p (a x)) = -log (w (aux x)) + log B) ∧
      ∀ x ∈ S, ∀ y ∈ S, a x = a y → detail x = detail y → x = y := by
  classical
  let T (j : ℕ) (d : β) := S.filter (fun y => aux y = j ∧ detail y = d)
  choose f hf hi using (fun j d => numbering (T j d))
  let i (x : α) := f (aux x) (detail x) x
  let a (x : α) := Nat.pair (aux x) (i x)
  let p (k : ℕ) := w k.unpair.1 / B
  have H : (0 : ℝ) < B := by exact_mod_cast hb
  have key (x : α) : (a x).unpair = (aux x, i x) := Nat.unpair_pair _ _
  have mem (x : α) (hx : x ∈ S) : x ∈ T (aux x) (detail x) :=
    mem_filter.mpr ⟨hx,rfl,rfl⟩
  refine ⟨a,p,?_,?_,?_,?_⟩
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    rw [show p (a x) = w (aux x) / B by simp [p,key]]
    exact div_pos (pos _ (mem_image_of_mem _ hx)) H
  · let R := (S.image aux) ×ˢ range B
    have hs : S.image a ⊆ R.image (fun u => Nat.pair u.1 u.2) := by
      intro j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      exact mem_image.mpr ⟨(aux x,i x),mem_product.mpr ⟨mem_image_of_mem _ hx,
        mem_range.mpr (lt_of_lt_of_le (hf _ _ _ (mem _ hx)) (bound _ hx))⟩,rfl⟩
    have hinj : Set.InjOn (fun u : ℕ × ℕ => Nat.pair u.1 u.2) R := by
      intro x _ y _ h
      simpa using congrArg Nat.unpair h
    refine le_trans (sum_le_sum_of_subset_of_nonneg hs ?_) ?_
    · intro k hk _
      obtain ⟨⟨j,r⟩,hjr,rfl⟩ := mem_image.mp hk
      simpa [p] using (div_pos (pos j (mem_product.mp hjr).1) H).le
    · rw [sum_image hinj, sum_product]
      apply le_trans (le_of_eq ?_) budget
      refine sum_congr rfl fun j _ => ?_
      simp [p, mul_div_cancel₀, H.ne']
  · intro x hx
    have hp := pos _ (mem_image_of_mem _ hx)
    unfold p
    rw [key]
    change -log (w (aux x) / B) = _
    rw [log_div hp.ne' H.ne']
    ring
  · intro x hx y hy he hd
    have eq := congrArg Nat.unpair he
    rw [key,key,Prod.mk.injEq] at eq
    have hi' := eq.2
    have hx' := mem x hx
    unfold i at hi'
    rw [eq.1,hd] at hx' hi'
    exact hi _ _ hx' (mem _ hy) hi'

end Index

variable {K : Subfield ℝ} {P : Finset (Plane K)} {M B : ℕ}

structure Readings (P : Finset (Plane K)) (M : ℕ) extends SiteTests P M where
  aux : Plane K → ℕ
  weight : ℕ → ℝ
  pos : ∀ j ∈ (firstGaps P).image aux, 0 < weight j
  budget : ∑ j ∈ (firstGaps P).image aux, weight j ≤ 1
  cheap : (∑ t ∈ triples P, -log (weight (aux (output t).1))) ≤
    (triples P).card * (log P.card / 2000)

namespace Readings
variable (A : Readings P M)

def detail (x : Plane K) :=
  (Heron.sq x, fun f : {f : Plane K → ℕ // f ∈ A.tests} => f.val x)

open scoped Classical in
def cell (x : Plane K) :=
  (firstGaps P).filter fun y => A.aux y = A.aux x ∧ A.detail y = A.detail x

theorem finish (hb : 0 < B) (hn : B ^ 2000 ≤ P.card)
    (hclass : ∀ x ∈ firstGaps P, (A.cell x).card ≤ B) : Nonempty (SiteData P M) := by
  classical
  obtain ⟨a,p,hp,hbgt,hprice,hinj⟩ :=
    add_index (firstGaps P) A.aux A.detail A.weight A.pos A.budget hb hclass
  refine ⟨⟨A.toSiteTests,a,p,hp,hbgt,?_,?_⟩⟩
  · have hpow : (B : ℝ)^2000 ≤ P.card := by exact_mod_cast hn
    have hl := log_le_log (pow_pos (by exact_mod_cast hb : (0 : ℝ) < B) 2000) hpow
    rw [log_pow] at hl
    norm_num at hl
    calc
      _ = ∑ t ∈ triples P, (-log (A.weight (A.aux (output t).1)) + log B) := by
        exact sum_congr rfl fun t ht => hprice _ (gap_output (mem_image_of_mem output ht))
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
        linarith only [A.cheap, mul_le_mul_of_nonneg_left hl
          (Nat.cast_nonneg (triples P).card : (0 : ℝ) ≤ _)]
  · intro x hx y hy hd ha htests
    exact hinj _ hx _ hy ha (Prod.ext hd (funext fun f => htests f.val f.property))

end Readings

def BoundedReadings : Prop :=
  ∀ C b : ℕ, ∃ M B n₀ : ℕ, 0 < M ∧ 0 < B ∧
    ∀ K : Subfield ℝ, DegreeAtMost K b → ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    ∃ A : Readings P M, ∀ x ∈ firstGaps P, (A.cell x).card ≤ B

theorem sites_of_readings (h : BoundedReadings) : SiteInput := by
  intro C b
  obtain ⟨M,B,n,hM,hB,hq⟩ := h C b
  refine ⟨M, max n (B^2000), hM, ?_⟩
  intro K hK P hn hp hd
  obtain ⟨A,hA⟩ := hq K hK P (le_of_max_le_left hn) hp hd
  exact A.finish hB (le_of_max_le_right hn) hA

theorem recovery_of_readings (h : BoundedReadings) : RecoveryInput :=
  recovery_of_records (records_of_sites (sites_of_readings h))

end Erdos657.Lower
