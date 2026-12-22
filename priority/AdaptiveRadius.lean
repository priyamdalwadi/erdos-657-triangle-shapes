import GridRange
import TubePairs

/-!
# Radii adapted to a prescribed population

At each site take the least radius seeing m sites. A greedy selection
of disjoint disks in order of increasing radius works both for these
disks and for a fixed small fraction of these disks.
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P A D : Finset (Plane K)} {X : Plane K → ℂ}
  {m k C N J : ℕ} {r η L : ℝ} {R : Plane K → ℝ} {x y : Plane K}

theorem greedy_disks {α β : Type} (S : Finset α) (f : α → ℝ) (U : α → Finset β)
    (ne : ∀ x ∈ S, (U x).Nonempty) :
    ∃ A ⊆ S, Set.PairwiseDisjoint (A : Set α) U ∧
      ∀ y ∈ S, ∃ x ∈ A, f x ≤ f y ∧ ∃ z ∈ U x, z ∈ U y := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S
      exact ⟨∅,Subset.refl _,by simp,by simp⟩
    obtain ⟨x,hx,least⟩ := exists_min_image S f h
    let T := S.filter fun y => Disjoint (U x) (U y)
    have sub : T ⊆ S := filter_subset _ _
    have outside : x ∉ T := by
      intro ht
      obtain ⟨z,hz⟩ := ne x hx
      exact disjoint_left.mp (mem_filter.mp ht).2 hz hz
    obtain ⟨B,bt,pw,cover⟩ := ih T ⟨sub,fun e => outside (e hx)⟩
      (fun _ hy => ne _ (sub hy))
    refine ⟨insert x B,insert_subset hx (bt.trans sub),?_,?_⟩
    · intro u hu v hv diff
      rcases mem_insert.mp hu with rfl|hu₁ <;> rcases mem_insert.mp hv with rfl|hv₁
      · exact (diff rfl).elim
      · exact (mem_filter.mp (bt hv₁)).2
      · exact (mem_filter.mp (bt hu₁)).2.symm
      · exact pw hu₁ hv₁ diff
    intro y hy
    by_cases d : Disjoint (U x) (U y)
    · obtain ⟨a,ha,e⟩ := cover _ (mem_filter.mpr ⟨hy,d⟩)
      exact ⟨a,mem_insert_of_mem ha,e⟩
    exact ⟨x,mem_insert_self _ _,least _ hy,not_disjoint_iff.mp d⟩

structure Radii (P : Finset (Plane K)) (X : Plane K → ℂ) (m : ℕ) (r : ℝ)
    (R : Plane K → ℝ) : Prop where
  positive : 0 < r
  floor : ∀ x ∈ P, 4*r < R x
  large : ∀ x ∈ P, m ≤ (popBall P X x (R x)).card
  least : ∀ x ∈ P, ∀ t, m ≤ (popBall P X x t).card → R x ≤ t

theorem radii_exist (hr : 0 < r) (sp : Sparse P X r J) (hm : m ≤ P.card)
    (h : P.card < J*m) : ∃ R, Radii P X m r R := by
  have pos : 0 < m := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt h)
  have choose_radius (x : Plane K) (hx : x ∈ P) :
      ∃ s : ℝ, m ≤ (popBall P X x s).card ∧
        ∀ t, m ≤ (popBall P X x t).card → s ≤ t := by
    let U := P.image fun z => ‖X z-X x‖
    let V := U.filter fun t => m ≤ (popBall P X x t).card
    have step (S : Finset (Plane K)) (hs : S ⊆ P) (sz : m ≤ S.card) :
        ∃ z ∈ S, ‖X z-X x‖ ∈ V := by
      obtain ⟨z,hz,e⟩ := exists_max_image S (fun y => ‖X y-X x‖) (card_pos.mp (pos.trans_le sz))
      exact ⟨z,hz,mem_filter.mpr ⟨mem_image_of_mem (fun y => ‖X y-X x‖) (hs hz),
        sz.trans (card_le_card fun y hy => mem_filter.mpr ⟨hs hy,e y hy⟩)⟩⟩
    obtain ⟨z,_,hz⟩ := step P (Subset.refl _) hm
    have hv : V.Nonempty := ⟨_,hz⟩
    refine ⟨V.min' hv,(mem_filter.mp (min'_mem V hv)).2,?_⟩
    intro t ht
    obtain ⟨y,hy,hv'⟩ := step _ (filter_subset _ _) ht
    exact (min'_le _ _ hv').trans (mem_filter.mp hy).2
  choose! R big least using choose_radius
  refine ⟨R,hr,?_,big,least⟩
  intro x hx
  by_contra! le
  have small : popBall P X x (R x) ⊆ popBall P X x (4*r) :=
    fun _ hy =>
      mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.trans le⟩
  exact h.not_ge ((Nat.mul_le_mul_left _ ((big _ hx).trans (card_le_card small))).trans (sp _ hx))

theorem Radii.pos (h : Radii P X m r R) (hx : x ∈ P) : 0 < R x :=
  lt_trans (mul_pos (by norm_num) h.positive) (h.floor _ hx)

theorem Radii.lipschitz (h : Radii P X m r R) (hx : x ∈ P) (hy : y ∈ P) :
    R x ≤ R y + ‖X y-X x‖ := by
  refine h.least _ hx _ ((h.large _ hy).trans (card_le_card ?_))
  intro z hz
  obtain ⟨hz,e⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,(norm_sub_le_norm_sub_add_norm_sub _ (X y) _).trans
    (add_le_add e le_rfl)⟩

end Erdos657.Geometry.Grid
