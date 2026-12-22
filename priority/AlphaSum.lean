import AlphaTypes
import RevSpin

/-!
# Counting repeated residue values via ordered pairs
-/

noncomputable section
namespace Erdos657.Geometry.Residues
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate WithZero

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {F : Type} [Field F]
  {X Y : Plane K → F} {C M D : ℕ}

theorem count_rows {ι : Type} [DecidableEq ι] {A : Finset ι} {L : Finset (ι × ι)}
    (sub : L ⊆ A ×ˢ A) {J : ℕ}
    (small : ∀ x ∈ A, J * (A.filter fun y => (x,y) ∈ L).card ≤ A.card) :
    J * L.card ≤ A.card^2 := by
  have maps : Set.MapsTo Prod.fst (L : Set (ι × ι)) A :=
    fun _ h => (mem_product.mp (sub h)).1
  rw [card_eq_sum_card_fiberwise maps,mul_sum,sq,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => le_trans (Nat.mul_le_mul_left J ?_) (small x hx)
  apply card_le_card_of_injOn Prod.snd
  · intro p hp
    obtain ⟨hp,e⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_product.mp (sub hp)).2, by rw [← e]; exact hp⟩
  intro p hp q hq e
  exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) e

theorem thin_pairs {J : ℕ} {L : Finset (Plane K × Plane K)}
    (h : ¬ Heavy P X Y J) (sub : L ⊆ P ×ˢ P)
    (inj : ∀ x ∈ P, ∀ z ∈ P, ∀ w ∈ P, (x,z) ∈ L → (x,w) ∈ L →
      X z = X w ∧ Y z = Y w) : J * L.card ≤ P.card^2 := by
  refine count_rows sub fun x hx => ?_
  rcases (P.filter fun y => (x,y) ∈ L).eq_empty_or_nonempty with he|⟨w,hw⟩
  · rw [he,card_empty,mul_zero]; exact Nat.zero_le _
  obtain ⟨hw,lw⟩ := mem_filter.mp hw
  refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans
    (le_of_not_ge (show ¬ P.card ≤ J * (P.filter fun y => X y = X w ∧ Y y = Y w).card
      from fun k => h ⟨w,hw,k⟩))
  intro z hz
  obtain ⟨hz,lz⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,inj _ hx _ hz _ hw lz lw⟩

theorem counted {ι γ : Type} [DecidableEq ι] (A : Finset ι) (G : Finset γ) (T : γ → Finset ι)
    (sub : ∀ g ∈ G, T g ⊆ A) {N : ℕ}
    (bound : ∀ x ∈ A, (G.filter fun g => x ∈ T g).card ≤ N) :
    ∑ g ∈ G, (T g).card ≤ A.card * N := by
  have e (g) (hg : g ∈ G) : (T g).card = ∑ x ∈ A, if x ∈ T g then 1 else 0 := by
    have he : A.filter (· ∈ T g) = T g := by
      ext x
      exact mem_filter.trans ⟨And.right,fun h => ⟨sub g hg h,h⟩⟩
    rw [← sum_filter,he,sum_const,smul_eq_mul,mul_one]
  rw [sum_congr rfl e,sum_comm,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => ?_
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  exact bound x hx

theorem off_cost {G : Finset (Turn K)} {T : Turn K → Finset (Plane K)}
    {a : Turn K → Plane K → Plane K} {J : ℕ}
    (hp : Proper P) (h : ¬ Heavy P X Y J)
    (m : Motions P (fun x y => len (x,y)) G T a)
    (eq : ∀ g ∈ G, ∀ x ∈ T g, ∀ y ∈ T g, X x = X y ∧ Y x = Y y) :
    J * ∑ g ∈ G, (T g).offDiag.card ≤ P.card^3 := by
  let L := P.offDiag.filter fun p => X p.1 = X p.2 ∧ Y p.1 = Y p.2
  have sub : L ⊆ P ×ˢ P := by
    intro p hp'
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp (mem_filter.mp hp').1
    exact mem_product.mpr ⟨hx,hy⟩
  have size := thin_pairs h sub (by
    intro x _ z _ w _ i j
    obtain ⟨ix,iy⟩ := (mem_filter.mp i).2
    obtain ⟨jx,jy⟩ := (mem_filter.mp j).2
    exact ⟨ix.symm.trans jx,iy.symm.trans jy⟩)
  have s : ∀ g ∈ G, (T g).offDiag ⊆ L := by
    intro g hg p h₁
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp h₁
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨m.source _ hg hx,m.source _ hg hy,ne⟩,
      eq _ hg _ hx _ hy⟩
  have pin : ∀ x ∈ P, Set.InjOn (fun y => len (x,y)) P :=
    fun x hx => proper_label hp x hx
  have overlap (p) (h₁ : p ∈ L) :
      (G.filter fun g => p ∈ (T g).offDiag).card ≤ P.card := by
    have ne := (mem_offDiag.mp (mem_filter.mp h₁).1).2.2
    refine (card_le_card ?_).trans (m.overlap pin _ _ ne)
    intro g hg
    obtain ⟨hg,e⟩ := mem_filter.mp hg
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp e
    simp only [hits,mem_filter]
    exact ⟨hg,hx,hy⟩
  refine (Nat.mul_le_mul_left _ (counted L G _ s overlap)).trans ?_
  rw [← mul_assoc,show P.card^3 = P.card^2 * P.card by ring]
  exact Nat.mul_le_mul_right _ size

#print axioms off_cost
end Erdos657.Geometry.Residues
