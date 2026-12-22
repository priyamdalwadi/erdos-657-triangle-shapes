import GeoTreeComplex

/-!
# A geometric bound for the rich part of a family of motions

One terminal resolution is used for the centers, and a coarser one for
the target parents. The different branches can have unrelated radii.
The angle restriction is measured relative to a projection of the
finite center configuration.
-/

noncomputable section
namespace Erdos657.Geometry.Tree
open Finset Erdos657.Packing Erdos657.Geometry.Grid
open scoped Classical

variable {ι α β γ Λ : Type} {P : Finset ι} {G : Finset γ} {S : γ → Finset ι}
  {a : γ → ι → ι} {d : ι → ι → Λ} {ε η k ν A : ℝ} {L : ℕ}

private theorem image_coarser [DecidableEq α] [DecidableEq β]
    (f : ι → β) (q : ι → α) (h : Refines P f q) :
    (P.image f).card ≤ (P.image q).card := by
  rcases P.eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  let t (a : α) := if w : ∃ y ∈ P, q y = a then f w.choose else f x
  refine le_trans (card_le_card (show P.image f ⊆ (P.image q).image t from ?_)) card_image_le
  intro b hb
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have w : ∃ z ∈ P, q z = q y := ⟨y,hy,rfl⟩
  refine mem_image.mpr ⟨q y,mem_image_of_mem _ hy,?_⟩
  simp only [t,dite_eq_left w]
  exact h _ w.choose_spec.1 _ hy w.choose_spec.2

set_option maxHeartbeats 800000 in
theorem complex_tail [DecidableEq α]
    (m : Motions P d G S a) (pin : ∀ x ∈ P, Set.InjOn (d x) P)
    (hk : 0 < k) (big : ∀ g ∈ G, 2*(k+1) ≤ ((S g).card:ℝ)) (hl : 0 < L)
    (he : 0 < ε) (hn : 0 ≤ η) (ha : 0 < A)
    (X Z : ι → ℂ) (R : ℕ → ι → ℝ) (q : ι → α)
    (endpts : ((P.image Z).card:ℝ) ≤ k)
    (parents : ∀ x ∈ P, ∀ y ∈ P, q y = q x → ‖Z y-Z x‖ ≤ R L x)
    (small : ∀ z ∈ P, (P.image q).card * ((cell P Z (Z z)).card:ℝ) ≤ η * P.card)
    (cuts : MetricCuts P Z R L ε A)
    (terminal : ∀ x ∈ P, 16*‖X x-Z x‖ ≤ R L x)
    (resolution : ∀ x ∈ P, ∀ y ∈ P, Z y ≠ Z x → 16*A*‖X x-Z x‖ ≤ ‖Z y-Z x‖)
    (ω : ℂ) (unit : ‖ω‖ ≤ 1) (sep : separated P Z ω A)
    (pos : 0 ≤ ν) (one : ν ≤ 1) (fine : ν*A ≤ 1/4)
    (near : ∀ g ∈ G, ∀ x ∈ S g, ∀ y ∈ S g,
      ‖(X (a g y)-X (a g x)) - (X y-X x)‖ ≤ ν*‖X y-X x‖) :
    ∑ g ∈ G, ((S g).card:ℝ)^2 ≤
      (8*η + 12*ε + 4/k + 512/(L*ε^2)) * (P.card:ℝ)^3 := by
  let W := project ω Z
  have c := cuts.scalar ha unit sep
  have fix : Refines P W Z := fun x _ y _ e => by simp only [W,project,e]
  have num := (Nat.cast_le.mpr (image_coarser W Z fix)).trans endpts
  have p : Precision P W (roundError X Z) R L := by
    refine ⟨terminal,?_⟩
    intro x hx y hy ne
    have nz : Z y ≠ Z x := fun e => ne (fix _ hy _ hx e)
    apply le_of_mul_le_mul_left _ ha
    unfold W roundError
    linarith only [resolution x hx y hy nz,sep x hx y hy]
  refine shadow_tail m pin hk big hl he hn W (roundError X Z) R num c p ?_
    (fun g hg => near_shadow (m.source g hg) unit sep pos one fine (near g hg))
  have finer : Refines P (address P W R L) q := by
    intro y hy x hx eq
    exact (c.frame.tag le_rfl hx hy).mpr
      ((cuts.close ha unit sep le_rfl hx hy).mpr (parents x hx y hy eq))
  have le := image_coarser _ _ finer
  intro z hz
  have sub : cell P W (W z) ⊆ cell P Z (Z z) := by
    intro x hx
    obtain ⟨hx,e⟩ := mem_cell.mp hx
    have ub := sep z hz x hx
    change W x = W z at e
    change ‖Z x-Z z‖ ≤ A * |W x-W z| at ub
    rw [e,sub_self,abs_zero,mul_zero] at ub
    exact mem_cell.mpr ⟨hx,sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ub (norm_nonneg _)))⟩
  refine le_trans ?_ (small z hz)
  apply mul_le_mul _ (Nat.cast_le.mpr (card_le_card sub)) (by positivity) (by positivity)
  apply Nat.cast_le.mpr
  convert le using 3

#print axioms complex_tail
end Erdos657.Geometry.Tree
