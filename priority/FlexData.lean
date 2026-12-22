import ClassJoined

/-!
# Packing arrays constrained by comparisons over arbitrary coefficient fields

The coordinates need not extend to a field embedding. The difference
identities and the two signs are required only on the given population.
-/

noncomputable section
namespace Erdos657.Geometry.Arrays
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {K : Subfield ℝ} {U : Finset (Plane K)} {I : Finset (Plane K → Vec)}
  {E : Finset (PairSite K)} {C N : ℕ} {R ε ρ : ℝ}


def Admissible (U : Finset (Plane K)) (R : ℝ) (Y : Plane K → Vec) : Prop :=
  Core.Normalized U R Y ∧
  (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ w ∈ U,
    lengthLabel x y = lengthLabel z w →
    Rigidity.distSq (Y x) (Y y) = Rigidity.distSq (Y z) (Y w)) ∧
  ∃ a b : Turn K → ℂ,
    (∀ g, ‖a g‖ + ‖b g‖ = 1) ∧
    (∀ p : Quad K, a (spin (rev p)) = -(a (spin p)) ∧ b (spin (rev p)) = b (spin p)) ∧
    ∀ g, ‖(g.1 : ℂ)‖ = 1 → ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ w ∈ U,
      Hit g x z → Hit g y w →
      b g * ((Y z).1 - (Y w).1) = a g * ((Y x).1 - (Y y).1) ∧
      a g * ((Y z).2 - (Y w).2) = b g * ((Y x).2 - (Y y).2)

def ArrayPacking : Prop :=
  ∀ C : ℕ, ∀ R δ : ℝ, 0 < δ → ∃ B n₀ : ℕ, ∀ K : Subfield ℝ, ∀ U : Finset (Plane K),
    n₀ ≤ U.card → Proper U → (distances U).card ≤ C * U.card →
    ∃ bin : (Plane K → Vec) → Fin B,
      ∀ X Y, Admissible U R X → Admissible U R Y → bin X = bin Y → Core.gap U X Y < δ

def Residual : Prop :=
  ∀ C : ℕ, ∀ R η : ℝ, 1 ≤ R → 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ,
    ∀ K : Subfield ℝ, ∀ U : Finset (Plane K), n₀ ≤ U.card → Proper U →
    (distances U).card ≤ C * U.card →
    ∀ I : Finset (Plane K → Vec), (∀ X ∈ I, Admissible U R X) →
    Selected U I ε →
    mass U I (noise I first) ≤ ε * I.card * (U.card : ℝ)^2 →
    mass U I (noise I second) ≤ ε * I.card * (U.card : ℝ)^2 →
    mixed U I first second ≤ η * I.card * (U.card : ℝ)^2

theorem gap_labels {Y : Plane K → Vec} (ha : Admissible U R Y) :
    ∃ w : K → ℂ, (∀ r ∈ allLabels U, ‖w r‖ ≤ 4 * R ^ 2) ∧
      ∀ x ∈ U, ∀ y ∈ U, Rigidity.distSq (Y x) (Y y) = w (lengthLabel x y) := by
  let E (r : K) (p : Plane K × Plane K) :=
    p.1 ∈ U ∧ p.2 ∈ U ∧ lengthLabel p.1 p.2 = r
  let w (r : K) : ℂ :=
    if h : ∃ p, E r p then Rigidity.distSq (Y h.choose.1) (Y h.choose.2) else 0
  refine ⟨w, ?_, ?_⟩
  · intro r _
    unfold w
    split
    · rename_i h
      obtain ⟨ha₁,hb₁⟩ := ha.1.2.2.2.2 _ h.choose_spec.1
      obtain ⟨ha₂,hb₂⟩ := ha.1.2.2.2.2 _ h.choose_spec.2.1
      rw [Rigidity.distSq, norm_mul]
      have l := (norm_sub_le _ _).trans (add_le_add ha₁ ha₂)
      have r := (norm_sub_le _ _).trans (add_le_add hb₁ hb₂)
      exact (mul_le_mul l r (norm_nonneg _) ((norm_nonneg _).trans l)).trans_eq (by ring)
    · rw [norm_zero]
      positivity
  intro x hx y hy
  have e : ∃ p, E (lengthLabel x y) p := ⟨(x,y), hx, hy, rfl⟩
  unfold w
  rw [dite_eq_left e]
  exact ha.2.1 x hx y hy _ e.choose_spec.1 _ e.choose_spec.2.1 e.choose_spec.2.2.symm

theorem labels_size (hu : U.Nonempty) (hd : (distances U).card ≤ C*U.card) :
    (allLabels U).card ≤ (2*C+1)*U.card := by
  rw [allLabels,add_mul,one_mul]
  have h := card_pos.mpr hu
  exact (card_insert_le _ _).trans (Nat.add_le_add (hd.trans (Nat.mul_le_mul_right _ (by omega))) h)

end Erdos657.Geometry.Arrays
