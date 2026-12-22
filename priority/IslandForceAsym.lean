import IslandForceCore

/-!
# Unequal sizes of the two match families

Divide the larger family into groups on the scale of the smaller
family. Only the larger family is subdivided. In particular no
restriction on the total number of endpoint labels is needed.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {E L : Finset (Plane K × Plane K)}
  {C R H D I : ℕ} {S : Finset (Quad K)} {p : Quad K}
  {α β ι : Type}

theorem chunk_filter [DecidableEq α] (A : Finset ι) (f : ι → α)
    {T : Finset α} {m b k Z : ℕ} (size : T.card ≤ m*b)
    (test : ∀ U ⊆ T, U.card ≤ b → k*(A.filter fun p => f p ∈ U).card ≤ Z) :
    k*(A.filter fun p => f p ∈ T).card ≤ m*Z := by
  induction m generalizing T with
  | zero =>
    have h := card_eq_zero.mp (by simpa using size : T.card = 0)
    simp [h]
  | succ m ih =>
    by_cases sm : T.card ≤ b
    · exact (test T (Subset.refl _) sm).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    obtain ⟨U,sub,sz⟩ := exists_subset_card_eq (by omega : b ≤ T.card)
    have rest : (T \ U).card ≤ m*b := by
      rw [card_sdiff_of_subset sub,sz]
      rw [Nat.succ_mul] at size
      omega
    have h := ih rest (fun V vs => test V (vs.trans sdiff_subset))
    have incl : (A.filter fun p => f p ∈ T) ⊆
        (A.filter fun p => f p ∈ T \ U) ∪ (A.filter fun p => f p ∈ U) := by
      intro p hp
      obtain ⟨hp,e⟩ := mem_filter.mp hp
      by_cases hu : f p ∈ U
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,hu⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨hp,mem_sdiff.mpr ⟨e,hu⟩⟩)
    refine (Nat.mul_le_mul_left _ ((card_le_card incl).trans (card_union_le _ _))).trans ?_
    rw [mul_add,Nat.succ_mul]
    exact Nat.add_le_add h (test U sub sz.le)

def Directed (S : Finset (Quad K)) (A B : Finset (Plane K × Plane K)) :=
  ∀ p ∈ S, p.1.1 ≠ p.1.2 ∧ (p.1.1,p.2.2) ∈ A ∧ (p.1.2,p.2.1) ∈ B

theorem roundup {m n : ℕ} (hm : 0 < m) (le : m ≤ n) :
    n ≤ m*(n/m+1) ∧ m*(n/m+1) ≤ 2*n := by
  have h := Nat.mod_add_div n m
  have h' := Nat.mod_lt n hm
  rw [mul_add,mul_one]
  omega

set_option maxHeartbeats 900000 in
theorem grouped_upper (C R : ℕ) (hr : 0 < R) :
    ∃ n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ A ⊆ P ×ˢ P, ∀ B ⊆ P ×ˢ P, ∀ m : ℕ,
    R^2*A.card ≤ P.card^2 → R^2*B.card ≤ m*P.card^2 →
    ∀ S ⊆ cycles P P, Directed S A B → ∀ H : ℕ, Multiplicity S H →
    R^3*S.card ≤ m*(40674721*H*P.card^3) := by
  obtain ⟨n,f⟩ := localized C (R^3) (by positivity)
  refine ⟨n+R,?_⟩
  intro K P hn hp hd A ha B hb m small size S hs h H mult
  let b := P.card^2/R^2+1
  have r := roundup (pow_pos hr 2) (Nat.pow_le_pow_left (by omega : R ≤ P.card) 2)
  have chunk : B.card ≤ m*b := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hr 2)
    exact size.trans ((Nat.mul_le_mul_left _ r.1).trans_eq (mul_left_comm _ _ _))
  let t (p : Quad K) := (p.1.2,p.2.1)
  have all : S.filter (fun p => t p ∈ B) = S := filter_true_of_mem (fun _ h' => (h _ h').2.2)
  conv_lhs => rhs; rw [← all]
  refine chunk_filter S t chunk ?_
  intro U sub sz
  let T := S.filter fun p => t p ∈ U
  have directed : Matches T (A ∪ U) := by
    intro p hp
    obtain ⟨hp,e⟩ := mem_filter.mp hp
    exact ⟨(h p hp).1,mem_union_left _ (h p hp).2.1,mem_union_right _ e⟩
  have sm : R^2*(A ∪ U).card ≤ (2*P.card)^2 := by
    have l : R^2*U.card ≤ 2*P.card^2 := (Nat.mul_le_mul_left _ sz).trans r.2
    refine (Nat.mul_le_mul_left _ (card_union_le _ _)).trans ?_
    rw [mul_add,mul_pow]
    omega
  have lo := f K P (by omega) hp hd (A ∪ U) (union_subset ha (sub.trans hb))
    T ((filter_subset _ _).trans hs) directed H (mult.mono (filter_subset _ _))
  have cost := sqrt_cost sm
  change R^3*T.card ≤ _
  linarith only [lo,Nat.mul_le_mul_left H cost]

theorem asymmetric_upper (C R : ℕ) (hr : 0 < R) :
    ∃ n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ A ⊆ P ×ˢ P, ∀ B ⊆ P ×ˢ P, ∀ T : ℕ, 0 < T → T ≤ R →
    R^2*A.card ≤ P.card^2 → T^2*B.card ≤ P.card^2 →
    ∀ S ⊆ cycles P P, Directed S A B → ∀ H : ℕ, Multiplicity S H →
    R*T^2*S.card ≤ 81349442*H*P.card^3 := by
  obtain ⟨n,f⟩ := grouped_upper C R hr
  refine ⟨n,?_⟩
  intro K P hn hp hd A ha B hb T ht le small size S hs h H mult
  let m := R^2/T^2+1
  have r := roundup (pow_pos ht 2) (Nat.pow_le_pow_left le 2)
  have large : R^2*B.card ≤ m*P.card^2 := by
    calc
      _ ≤ T^2*m*B.card := Nat.mul_le_mul_right _ r.1
      _ = m*(T^2*B.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ size
  have lo := f K P hn hp hd A ha B hb m small large S hs h H mult
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hr 2)
  have cap : T^2*m ≤ 2*R^2 := r.2
  linarith only [Nat.mul_le_mul_left (T^2) lo,Nat.mul_le_mul_right (H*P.card^3) cap]

#print axioms asymmetric_upper
end Erdos657.Geometry.IslandForce
