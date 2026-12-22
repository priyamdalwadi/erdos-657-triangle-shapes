import VFlowExactPlane

/-!
# Three noncollinear pins with a dense common neighborhood
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Core Rigidity Derivative
open scoped Classical Pointwise

variable {P G : Finset Point} {o e : G} {W : Finset G}

namespace PinTest

variable {ι : Type} {U X : Finset ι} {R : ι → ι → Prop} {k : ℕ}

def neighbors (U : Finset ι) (R : ι → ι → Prop) (x : ι) := U.filter (R x)

def count (X U : Finset ι) (R : ι → ι → Prop) := ∑ x ∈ X, (neighbors U R x).card

theorem large_left (pos : 0 < U.card) (h : X.card*U.card ≤ k*count X U R) :
    ∃ A ⊆ X, X.card ≤ 2*k*A.card ∧ ∀ i ∈ A, U.card ≤ 2*k*(neighbors U R i).card := by
  let A := X.filter fun i => U.card ≤ 2*k*(neighbors U R i).card
  refine ⟨A,filter_subset _ _,?_,fun _ hi => (mem_filter.mp hi).2⟩
  have upper : 2*k*count X U R ≤ X.card*U.card + A.card*(2*k*U.card) := by
    unfold count
    rw [mul_sum]
    calc
      _ ≤ ∑ i ∈ X, (U.card + if U.card ≤ 2*k*(neighbors U R i).card then 2*k*U.card else 0) := by
        apply sum_le_sum
        intro i _
        split
        · exact le_add_left (Nat.mul_le_mul_left _ (card_filter_le _ _))
        · omega
      _ = _ := by rw [sum_add_distrib,← sum_filter,sum_const,sum_const]; simp [A]
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [show 2*k*A.card*U.card = A.card*(2*k*U.card) by ring]
  rw [mul_assoc] at upper
  omega

theorem large_right (pos : 0 < X.card) (h : ∀ i ∈ X, U.card ≤ 2*k*(neighbors U R i).card) :
    ∃ A ⊆ U, U.card ≤ 4*k*A.card ∧
      ∀ i ∈ A, X.card ≤ 4*k*(neighbors X (fun y x => R x y) i).card := by
  have eq : count U X (fun y x => R x y) = count X U R := by
    simp only [count,neighbors,card_filter]
    rw [sum_comm]
  have b : U.card*X.card ≤ 2*k*count U X (fun y x => R x y) := by
    rw [eq,count,mul_sum,mul_comm U.card]
    simpa only [sum_const,smul_eq_mul] using sum_le_sum h
  simpa only [← mul_assoc,show 2 * 2 = (4:ℕ) from rfl] using large_left pos b

def cost (k : ℕ) := 4*k + 2*k*(4*k)*(4*k)*(4*k)

theorem rich_three (pos : 0 < U.card) (h : U.card^2 ≤ k*count U U R)
    {Y : ι → Vec} (span : ∀ A ⊆ U, U.card ≤ 4*k*A.card → Spans Y A) :
    ∃ o a b : ι, orient (Y o) (Y a) (Y b) ≠ 0 ∧
      ∃ W ⊆ U, U.card ≤ cost k * W.card ∧ ∀ x ∈ W, R x o ∧ R x a ∧ R x b := by
  rw [pow_two] at h
  obtain ⟨X,sx,hx,good⟩ := large_left pos h
  have nonempty {S : Finset ι} {j : ℕ} (h : U.card ≤ j*S.card) : 0 < S.card :=
    Nat.pos_of_mul_pos_left (pos.trans_le h)
  obtain ⟨A,_,ha,g₁⟩ := large_right (nonempty hx) good
  obtain ⟨o,ho⟩ := card_pos.mp (nonempty ha)
  let T (y x) := R x y
  let D := neighbors X T o
  have sd : D ⊆ X := filter_subset _ _
  have hd : U.card ≤ 2*k*(4*k)*D.card := by
    rw [mul_assoc (2*k)]
    exact hx.trans (Nat.mul_le_mul_left _ (g₁ o ho))
  obtain ⟨B,sb,hb,g₂⟩ := large_right (R := R) (X := D) (nonempty hd)
    (fun x hi => good _ (sd hi))
  obtain ⟨a,ha,ne⟩ := span B sb hb 1 0 (Or.inl one_ne_zero) (Y o).1
  simp only [one_mul,zero_mul,add_zero] at ne
  let E := neighbors D T a
  have se : E ⊆ D := filter_subset _ _
  have he : U.card ≤ 2*k*(4*k)*(4*k)*E.card := by
    rw [mul_assoc (2*k*(4*k))]
    exact hd.trans (Nat.mul_le_mul_left _ (g₂ a ha))
  obtain ⟨C,sc,hc,g₃⟩ := large_right (R := R) (X := E) (nonempty he)
    (fun x hi => good _ (sd (se hi)))
  obtain ⟨b,hb,hb'⟩ := span C sc hc (-((Y a).2 - (Y o).2)) ((Y a).1 - (Y o).1)
    (Or.inr (sub_ne_zero.mpr ne))
    (-((Y a).2 - (Y o).2)*(Y o).1 + ((Y a).1 - (Y o).1)*(Y o).2)
  let W := neighbors E T b
  have sw : W ⊆ E := filter_subset _ _
  refine ⟨o,a,b,?_,W,sw.trans (se.trans (sd.trans sx)),?_,?_⟩
  · intro det
    apply hb'
    unfold orient at det
    linear_combination det
  · have size := he.trans (Nat.mul_le_mul_left _ (g₃ b hb))
    rw [← mul_assoc _ (4*k)] at size
    exact size.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  exact fun x hi => ⟨(mem_filter.mp (se (sw hi))).2,(mem_filter.mp (sw hi)).2,
    (mem_filter.mp hi).2⟩

#print axioms rich_three
end PinTest
end Erdos657.Velocity.Flux
