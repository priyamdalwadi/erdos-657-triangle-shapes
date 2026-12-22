import GeoTreeWindow

/-!
# Partial bijections with disjoint graphs

A pair belongs to at most one partial bijection. This is enough to
bound the total energy on arbitrary endpoint partitions, with no
restriction on their sizes and no threshold for the domain sizes.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce
open Finset Erdos657.Packing Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {ι α β γ : Type} {P V : Finset ι} {G : Finset γ}
  {S : γ → Finset ι} {a : γ → ι → ι} {C I : ℕ} {ε : ℝ}

structure Family (P : Finset ι) (G : Finset γ) (S : γ → Finset ι) (a : γ → ι → ι) : Prop where
  source : ∀ g ∈ G, S g ⊆ P
  target : ∀ g ∈ G, ∀ x ∈ S g, a g x ∈ P
  inj : ∀ g ∈ G, Set.InjOn (a g) (S g)
  unique : ∀ g ∈ G, ∀ h ∈ G, ∀ x ∈ S g, x ∈ S h → a g x = a h x → g = h

theorem Family.restrict (m : Family P G S a) {D : γ → Finset ι} (h : ∀ g ∈ G, D g ⊆ S g) :
    Family P G D a := by
  refine ⟨fun g hg => (h g hg).trans (m.source g hg),
    fun g hg x hx => m.target g hg x (h g hg hx),
    fun g hg => (m.inj g hg).mono (h g hg),?_⟩
  exact fun g hg l hl x hx hy => m.unique g hg l hl x (h g hg hx) (h l hl hy)

def arc (a : γ → ι → ι) (p : Σ _ : γ, ι) : ι × ι := (p.2,a p.1 p.2)

theorem Family.count (m : Family P G S a) (B : Finset (ι × ι))
    (sub : ∀ g ∈ G, ∀ x ∈ S g, (x,a g x) ∈ B) :
    ∑ g ∈ G, (S g).card ≤ B.card := by
  rw [← card_sigma]
  apply card_le_card_of_injOn (arc a)
  · intro p hp
    obtain ⟨hg,hx⟩ := mem_sigma.mp hp
    exact sub _ hg _ hx
  rintro ⟨g,x⟩ hg ⟨h,y⟩ hh e
  obtain ⟨hg,hx⟩ := mem_sigma.mp hg
  obtain ⟨hh,hy⟩ := mem_sigma.mp hh
  have eq : x = y := congrArg Prod.fst e
  subst y
  have id := m.unique g hg h hh x hx hy (congrArg Prod.snd e)
  subst h
  rfl

theorem Family.mass (m : Family P G S a) :
    ∑ g ∈ G, (S g).card ≤ P.card^2 := by
  rw [sq,← card_product]
  exact m.count _ fun g hg x hx => mem_product.mpr ⟨m.source g hg hx,m.target g hg x hx⟩

theorem total_budget (m : Family P G S a) (p : γ → ι → α) (q : ι → β) :
    2 * ((∑ g ∈ G, cost P (p g) (S g)) + (∑ g ∈ G, cost P q (targets S a g))) ≤
      4*(P.card:ℝ)^3 := by
  have cap {δ : Type} (r : ι → δ) (D : Finset ι) (sub : D ⊆ P) :
      cost P r D ≤ (D.card:ℝ)*P.card := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx => ?_
    exact (sum_le_sum_of_subset_of_nonneg sub
      (fun y _ _ => weight_nonneg _ _ _ _)).trans_eq (row_sum _ (sub hx))
  have small : ∑ g ∈ G, ((S g).card:ℝ)*P.card ≤ (P.card:ℝ)^3 := by
    rw [← sum_mul,pow_succ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast m.mass) (by positivity)
  have left := (sum_le_sum fun g hg => cap (p g) _ (m.source g hg)).trans small
  have right : ∑ g ∈ G, cost P q (targets S a g) ≤ (P.card:ℝ)^3 := by
    refine le_trans (sum_le_sum ?_) small
    intro g hg
    refine (cap q _ (image_subset_iff.mpr (m.target g hg))).trans_eq ?_
    rw [card_image_of_injOn (m.inj g hg)]
  linarith only [left,right]

#print axioms total_budget
end Erdos657.Geometry.IslandForce
