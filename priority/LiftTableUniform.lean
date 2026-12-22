import LiftTableSeq

/-!
# A uniform separation constant at each finite arity

There are finitely many lists of equalities and product identities on
a fixed finite index type. Any counterexamples at increasing cutoffs
and vanishing separations have a subsequence with a common list.
-/
noncomputable section
namespace Erdos657.Geometry.Arrays.Table
open scoped Classical

variable {ι : Type}

def Fit {F : Type} [Field F] (x : ι → F) (μ : ℝ) : Prop :=
  ∃ y : ι → ℂ, (∀ i, ‖y i‖ ≤ 1) ∧ (∀ i j, x i ≠ x j → μ ≤ ‖y i - y j‖) ∧
    ∀ a b c d e f g h, Relations x a b c d e f g h → Relations y a b c d e f g h

private structure Row (ι : Type) where
  carrier : Type
  inst : Field carrier
  values : ι → carrier

attribute [local instance] Row.inst

theorem uniform (ι : Type) [Fintype ι] :
    ∃ r : ℕ, ∃ μ : ℝ, 0 < μ ∧
      ∀ (F : Type) [Field F], r ≤ ringChar F → ∀ x : ι → F, Fit x μ := by
  by_contra fail
  have bad (n : ℕ) : ∃ z : Row ι, n ≤ ringChar z.carrier ∧
      ¬ Fit z.values (1 / ((n : ℝ) + 1)) := by
    by_contra! no
    refine fail ⟨n, 1 / ((n : ℝ) + 1), by positivity, ?_⟩
    intro F fld hc x
    exact no ⟨F, fld, x⟩ hc
  choose rows grow miss using bad
  let pat := fun n => (Equalities (rows n).values, Relations (rows n).values)
  have h₁ : Finite (ι → ι → ι → ι → Prop) := inferInstance
  have h₂ : Finite (ι → ι → ι → ι → ι → ι → ι → ι → Prop) := inferInstance
  obtain ⟨s,inf⟩ := Finite.exists_infinite_fiber pat
  choose N hN hgt using fun n => (Set.infinite_coe_iff.mp inf).exists_gt n
  have fixed (m n : ℕ) : pat (N m) = pat (N n) :=
    (show pat (N m) = s from hN m).trans (show pat (N n) = s from hN n).symm
  obtain ⟨x, eq, rel⟩ := sequence_lift (fun n => (rows (N n)).carrier)
    (fun n => (rows (N n)).values) (fun n => (hgt n).trans_le (grow (N n)))
    (fun m n => congrArg Prod.fst (fixed m n)) (fun m n => congrArg Prod.snd (fixed m n))
  obtain ⟨μ, hμ, y, bound, dist, keep⟩ := rescale x
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hμ
  refine miss (N n) ⟨y, bound, ?_, ?_⟩
  · intro i j h
    refine le_trans ?_ (dist i j (eq n i j h))
    exact (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr (hgt n).le) (1 : ℝ))).trans hn.le
  intro a b c d e f g h p
  exact keep a b c d e f g h (rel n a b c d e f g h p)

end Erdos657.Geometry.Arrays.Table
