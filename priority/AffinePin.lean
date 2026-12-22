import AffineDense

/-! # One pin with many frequently occurring lengths -/

noncomputable section
namespace Erdos657.Affine
open Finset Erdos657.Core Reduction Shapes Selection
open scoped Classical

theorem rich_pairs {P G J : Finset Point} {K : Subfield ℝ} {o : Point} {m : ℕ}
    {r : ℝ} (hp : Proper P) (sub : G ⊆ P) (ho : o ∈ P) (sj : J ⊆ P)
    (rich : ∀ y ∈ J, m ≤ (edges d G (d o y)).card)
    (field : ∀ y ∈ J, r*d o y ∈ K) :
    J.card * m ≤ fieldPairs P K r := by
  let E := (P ×ˢ P).filter fun z => r*d z.2 z.1 ∈ K
  let D := J.image (d o)
  let f : Point × Point → ℝ := fun z => d z.2 z.1
  have count : E.card = fieldPairs P K r := by
    simp only [E,fieldPairs,mass,nbr,card_filter,sum_product]
  have inj : D.card = J.card := card_image_of_injOn ((pin_inj hp ho).mono sj)
  calc
    J.card*m = ∑ _t ∈ D, m := by rw [sum_const,smul_eq_mul,inj]
    _ ≤ ∑ t ∈ D, (E.filter fun z => f z = t).card := by
      apply sum_le_sum
      intro t ht
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
      refine (rich y hy).trans (card_le_card ?_)
      intro z hz
      obtain ⟨hs,eq⟩ := mem_filter.mp hz
      obtain ⟨hx,hp',_⟩ := mem_offDiag.mp hs
      have e : d z.2 z.1 = d o y := (d_symm _ _).trans eq
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨sub hx,sub hp'⟩,
        by rw [e]; exact field y hy⟩,e⟩
    _ ≤ E.card := by rw [sum_card_fiberwise_eq_card_filter]; exact card_filter_le _ _
    _ = _ := count

theorem pin_field (C b A B : ℕ) :
    ∃ n : ℕ, ∀ P : Finset Point, n ≤ P.card → Proper P →
    ∀ G ⊆ P, ∀ o ∈ P, ∀ J ⊆ P, P.card ≤ A*J.card →
    (∀ y ∈ J, P.card ≤ B * (edges d G (d o y)).card) →
    ∀ K : Subfield ℝ, DegreeAtMost K b → ∀ r : ℝ, r ≠ 0 →
    (∀ y ∈ J, r*d o y ∈ K) → C*P.card < (distances P).card := by
  obtain ⟨n,h⟩ := dense_field C b (A*B)
  refine ⟨n+1,?_⟩
  intro P hn hp G sub o ho J sj hj rich K hk r hr field
  have pos := Nat.pos_of_mul_pos_left ((by omega : 0 < P.card).trans_le hj)
  obtain ⟨y,hy,small⟩ := exists_min_image J (fun x => (edges d G (d o x)).card) (card_pos.mp pos)
  have pairs := rich_pairs hp sub ho sj small field
  apply h P (by omega) hp K hk r hr
  rw [_root_.sq]
  exact (Nat.mul_le_mul hj (rich y hy)).trans ((mul_mul_mul_comm _ _ _ _).le.trans
    (Nat.mul_le_mul_left _ pairs))

#check pin_field
#print axioms pin_field
end Erdos657.Affine
