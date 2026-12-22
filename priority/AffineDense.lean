import AffinePopular
import AffineAvoid

/-!
# A dense graph of squared distances in one scaled number field suffices

The count includes all ordered pairs, even the diagonal. No field
assumption on coordinates or choice of pins is needed.
-/

noncomputable section
namespace Erdos657.Affine
open Finset Erdos657.Core Reduction Shapes
open scoped Classical

def fieldPairs (P : Finset Point) (K : Subfield ℝ) (r : ℝ) : ℕ :=
  mass P P (fun x p => r * d p x ∈ K)

def factor (M : ℕ) := 4*M + 2*M*(4*M)*(4*M)*(4*M)

theorem sparse {P : Finset Point} {K : Subfield ℝ} {r : ℝ} {M : ℕ}
    (pos : 0 < P.card) (hr : r ≠ 0) (avoid : Avoids P K (factor M)) :
    M * fieldPairs P K r < P.card^2 := by
  let R := fun x p => r * d p x ∈ K
  let T := fun p x => R x p
  by_contra! big
  change P.card^2 ≤ M * mass P P R at big
  rw [_root_.sq] at big
  obtain ⟨X,sx,hxm,good⟩ := popular pos big
  have first (S : Finset Point) (h : S ⊆ P) (n : P.card ≤ 4*M*S.card) : ¬ Areas S K :=
    avoid S h (n.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  have nonempty {S : Finset Point} {k : ℕ} (h : P.card ≤ k*S.card) : 0 < S.card :=
    Nat.pos_of_mul_pos_left (pos.trans_le h)
  obtain ⟨U,su,hum,pin0⟩ := popular_pins (P := P) (M := M) (R := R) (nonempty hxm)
    good
  obtain ⟨o,ho⟩ := card_pos.mp (nonempty hum)
  let Y := nbr X T o
  have sy : Y ⊆ X := filter_subset _ _
  have hym : P.card ≤ 2*M*(4*M)*Y.card := by
    rw [mul_assoc (2*M)]
    exact hxm.trans (Nat.mul_le_mul_left _ (pin0 o ho))
  obtain ⟨V,sv,hvm,pin1⟩ := popular_pins (P := P) (M := M) (R := R) (nonempty hym)
    (fun x h => good x (sy h))
  obtain ⟨a,ha,ne⟩ := second (first V sv hvm) o
  let Z := nbr Y T a
  have sz : Z ⊆ Y := filter_subset _ _
  have hzm : P.card ≤ 2*M*(4*M)*(4*M)*Z.card := by
    rw [mul_assoc (2*M*(4*M))]
    exact hym.trans (Nat.mul_le_mul_left _ (pin1 a ha))
  obtain ⟨W,sw,hwm,pin2⟩ := popular_pins (P := P) (M := M) (R := R) (nonempty hzm)
    (fun x h => good x (sy (sz h)))
  obtain ⟨b,hb,nz⟩ := off_line (first W sw hwm) o a ne
  let B := nbr Z T b
  have sb : B ⊆ Z := filter_subset _ _
  have hbm : P.card ≤ 2*M*(4*M)*(4*M)*(4*M)*B.card := by
    rw [mul_assoc (2*M*(4*M)*(4*M))]
    exact hzm.trans (Nat.mul_le_mul_left _ (pin2 b hb))
  apply avoid B (sb.trans (sz.trans (sy.trans sx)))
    (hbm.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
  apply chart_areas
  apply pins_chart
  refine ⟨o,a,b,r,hr,nz,?_⟩
  intro x h
  exact ⟨(mem_filter.mp (sz (sb h))).2,(mem_filter.mp (sb h)).2,(mem_filter.mp h).2⟩

theorem dense_field (C b M : ℕ) :
    ∃ n : ℕ, ∀ P : Finset Point, n ≤ P.card → Proper P →
    ∀ K : Subfield ℝ, DegreeAtMost K b → ∀ r : ℝ, r ≠ 0 →
    P.card^2 ≤ M * fieldPairs P K r → C * P.card < (distances P).card := by
  obtain ⟨n,h⟩ := avoids C b (factor M)
  refine ⟨n+1,?_⟩
  intro P hn hp K hk r hr pairs
  by_contra! few
  exact (sparse (by omega : 0 < P.card) hr (h P (by omega) hp few K hk)).not_ge pairs

#check dense_field
#print axioms dense_field
end Erdos657.Affine
