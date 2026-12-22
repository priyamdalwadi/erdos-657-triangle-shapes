import RichJoined

/-!
# Bounding a family of subsets by separated label lists

If the selected representatives realize every membership pattern, the
trace on those representatives determines each set. Otherwise a fresh
pattern contributes a label list whose overlap with the earlier lists
is small. The label budget bounds how many times this can happen.
-/
namespace Erdos657.Lower.LocalSites
open Finset

variable {α β : Type} [DecidableEq α] [DecidableEq β]

private def profile (F : Finset (Finset α)) (x : α) := F.filter fun A => x ∈ A

private theorem fresh_profile {P X : Finset α} {F : Finset (Finset α)}
    (sub : ∀ A ∈ F, A ⊆ P) (large : 2 ^ X.card < F.card) :
    ∃ x ∈ P, ∀ y ∈ X, profile F y ≠ profile F x := by
  by_contra! all
  apply large.not_ge
  rw [← card_powerset]
  apply card_le_card_of_injOn fun A => A ∩ X
  · exact fun _ _ => mem_powerset.mpr inter_subset_right
  intro A hA B hB eq
  change A ∩ X = B ∩ X at eq
  ext x
  by_cases hx : x ∈ P
  · obtain ⟨y,hy,e⟩ := all x hx
    have same (T : Finset α) (ht : T ∈ F) : y ∈ T ↔ x ∈ T := by
      have he : T ∈ profile F y ↔ T ∈ profile F x := by rw [e]
      simpa only [profile, mem_filter, ht, true_and] using he
    rw [← same A hA, ← same B hB]
    have he : y ∈ A ∩ X ↔ y ∈ B ∩ X := by rw [eq]
    simpa only [mem_inter, hy, and_true] using he
  exact iff_of_false (fun ha => hx (sub A hA ha)) (fun hb => hx (sub B hB hb))

private theorem profile_separation {P : Finset α} {F : Finset (Finset α)}
    {L : α → Finset β} {D n : ℕ}
    (sep : ∀ A ∈ F, ∀ x ∈ A, ∀ y ∈ P, y ∉ A → (L x ∩ L y).card * D ≤ n)
    {x y : α} (hx : x ∈ P) (hy : y ∈ P) (diff : profile F x ≠ profile F y) :
    (L x ∩ L y).card * D ≤ n := by
  by_contra! h
  apply diff
  ext A
  simp only [profile, mem_filter]
  constructor
  · rintro ⟨ha,hat⟩
    exact ⟨ha,by_contra fun he => h.not_ge (sep A ha x hat y hy he)⟩
  rintro ⟨ha,hat⟩
  rw [inter_comm] at h
  exact ⟨ha,by_contra fun he => h.not_ge (sep A ha y hat x hx he)⟩

private theorem overlap_gain {n C M k : ℕ} {A G : Finset β}
    (hc : 0 < C) (hm : 0 < M) (hk : k ≤ 2*C*M)
    (hold : k*n ≤ G.card*(2*M)) (hnew : n ≤ A.card*M)
    (hloss : (G ∩ A).card*(4*C*M^2) ≤ k*n) :
    (k+1)*n ≤ (G ∪ A).card*(2*M) := by
  have bound : (G ∩ A).card * (2*M) ≤ n := by
    have scale : k*(2*M) ≤ 4*C*M^2 :=
      (Nat.mul_le_mul_right _ hk).trans_eq (by ring)
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 4*C*M^2)
    calc
      _ = (G ∩ A).card * (4*C*M^2) * (2*M) := by ring
      _ ≤ k*n*(2*M) := Nat.mul_le_mul_right _ hloss
      _ = n * (k*(2*M)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ scale
  have eq := congrArg (fun j : ℕ => j * (2*M)) (card_union_add_card_inter G A)
  linarith only [eq,hold,bound,hnew]

theorem class_packing {α β : Type} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (D : Finset β) (F : Finset (Finset α)) (L : α → Finset β)
    {n C M : ℕ} (hn : 0 < n) (hm : 0 < M) (hc : D.card ≤ C*n)
    (sub : ∀ A ∈ F, A ⊆ P)
    (hL : ∀ x ∈ P, L x ⊆ D ∧ n ≤ (L x).card*M)
    (sep : ∀ A ∈ F, ∀ x ∈ A, ∀ y ∈ P, y ∉ A → (L x ∩ L y).card*(4*C*M^2) ≤ n) :
    F.card ≤ 2^(2*C*M) := by
  by_contra! fail
  have build (k : ℕ) (hk : k ≤ 2*C*M+1) :
      ∃ X : Finset α, X.card ≤ k ∧
      ∃ G ⊆ D, k*n ≤ G.card*(2*M) ∧
      ∀ y ∈ P, (∀ z ∈ X, profile F z ≠ profile F y) →
        (G ∩ L y).card*(4*C*M^2) ≤ k*n := by
    induction k with
    | zero => exact ⟨∅, by simp, ∅, empty_subset _, by simp, by simp⟩
    | succ k ih =>
      have hk' : k ≤ 2*C*M := Nat.le_of_succ_le_succ hk
      obtain ⟨X,hX,G,hG,hgain,hloss⟩ := ih ((Nat.le_succ k).trans hk)
      have large : 2 ^ X.card < F.card :=
        (Nat.pow_le_pow_right (by decide : 0 < 2) (hX.trans hk')).trans_lt fail
      obtain ⟨x,hx,fresh⟩ := fresh_profile sub large
      obtain ⟨hd,hsize⟩ := hL x hx
      have hC : 0 < C := by
        have pos := hn.trans_le (hsize.trans
          (Nat.mul_le_mul_right M ((card_le_card hd).trans hc)))
        exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right pos)
      refine ⟨insert x X, (card_insert_le _ _).trans (Nat.succ_le_succ hX), G ∪ L x,
        union_subset hG hd, overlap_gain hC hm hk' hgain hsize (hloss x hx fresh), ?_⟩
      intro y hy hdiff
      have old := hloss y hy fun z hz => hdiff z (mem_insert_of_mem hz)
      have new := profile_separation sep hx hy (hdiff x (mem_insert_self _ _))
      have eq : (G ∪ L x) ∩ L y = (G ∩ L y) ∪ (L x ∩ L y) := by
        ext
        simp only [mem_inter,mem_union,or_and_right]
      rw [eq]
      refine (Nat.mul_le_mul_right _ (card_union_le _ _)).trans ?_
      rw [add_mul, Nat.succ_mul k]
      exact Nat.add_le_add old new
  obtain ⟨_,_,G,hG,hgain,_⟩ := build (2*C*M+1) le_rfl
  have upper := Nat.mul_le_mul_right (2*M) ((card_le_card hG).trans hc)
  linarith only [hgain,upper,hn]

end Erdos657.Lower.LocalSites
