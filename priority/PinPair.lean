import PinRules

/-!
# Two separated pins determine at most two residues

Subtracting the product equations at the two pins gives a linear
equation. The resulting factorization also covers the zero level
in arbitrary characteristic.
-/

noncomputable section
namespace Erdos657.Geometry.Residues
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {F : Type} [Field F]
  {X Y : Plane K → F} {C M D : ℕ}

private theorem two_alternatives {x y z w a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : x*y = z*w) (h' : (x-a)*(y-b) = (z-a)*(w-b)) :
    (x = z ∧ y = w) ∨ (x = a*w/b ∧ y = b*z/a) := by
  have line : b*(x-z) + a*(y-w) = 0 := by linear_combination h - h'
  have cross : (x-z)*(b*x-a*w) = 0 := by linear_combination x * line - a * h
  rcases mul_eq_zero.mp cross with e | e
  · have eq := sub_eq_zero.mp e
    rw [e,mul_zero,zero_add] at line
    exact Or.inl ⟨eq,sub_eq_zero.mp ((mul_eq_zero.mp line).resolve_left ha)⟩
  right
  constructor
  · rw [eq_div_iff hb,mul_comm]
    exact sub_eq_zero.mp e
  rw [eq_div_iff ha]
  linear_combination line - e

private def pinned (a p : F × F) : F := (p.1-a.1)*(p.2-a.2)

private theorem two_in_fiber (S : Finset (F × F)) {a b : F × F}
    (hx : b.1 ≠ a.1) (hy : b.2 ≠ a.2) (d : F × F) :
    (S.filter fun p => (pinned a p,pinned b p) = d).card ≤ 2 := by
  let T := S.filter fun p => (pinned a p,pinned b p) = d
  rcases T.eq_empty_or_nonempty with h|⟨q,hq⟩
  · change T.card ≤ 2
    simp [h]
  let q' := (a.1+(b.1-a.1)*(q.2-a.2)/(b.2-a.2),a.2+(b.2-a.2)*(q.1-a.1)/(b.1-a.1))
  have sub : T ⊆ {q,q'} := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
    have e : ((p.1-a.1)-(b.1-a.1))*((p.2-a.2)-(b.2-a.2)) =
        ((q.1-a.1)-(b.1-a.1))*((q.2-a.2)-(b.2-a.2)) := by
      simp only [sub_sub_sub_cancel_right]
      exact h₂
    rw [mem_insert,mem_singleton]
    rcases two_alternatives (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy) h₁ e with ⟨u,v⟩|⟨u,v⟩
    · exact Or.inl (Prod.ext (by linear_combination u) (by linear_combination v))
    right
    apply Prod.ext
    · exact sub_eq_iff_eq_add'.mp u
    exact sub_eq_iff_eq_add'.mp v
  exact (card_le_card sub).trans card_le_two

theorem two_pins {α : Type} (S₀ : Finset α) (f g : α → F) {a b : α}
    (hx : f b ≠ f a) (hy : g b ≠ g a) :
    (S₀.image fun x => (f x,g x)).card ≤
      (S₀.image fun x => (f x-f a)*(g x-g a)).card *
      (S₀.image fun x => (f x-f b)*(g x-g b)).card * 2 := by
  let S := S₀.image fun x => (f x,g x)
  let A := S₀.image fun x => (f x-f a)*(g x-g a)
  let B := S₀.image fun x => (f x-f b)*(g x-g b)
  let t := fun p => (pinned (f a,g a) p,pinned (f b,g b) p)
  have maps : Set.MapsTo t (S : Set (F × F)) (↑(A ×ˢ B) : Set (F × F)) := by
    intro p hp
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image.mpr ⟨x,hx',rfl⟩,mem_image.mpr ⟨x,hx',rfl⟩⟩
  rw [card_eq_sum_card_fiberwise maps]
  refine (sum_le_sum fun d _ => two_in_fiber S (a := (f a,g a)) (b := (f b,g b)) hx hy d).trans ?_
  rw [sum_const,smul_eq_mul,card_product]

#print axioms two_pins

end Erdos657.Geometry.Residues
