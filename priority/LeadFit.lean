import LeadPool
import LeadClump
import LeadBall

/-!
# Simultaneous leading radii in a common window

Reflecting the sites converts a first-coordinate quantile to the
corresponding second-coordinate quantile. At the larger parameter
the two closed balls cover almost all sites, even after intersection.
At the smaller parameter every open ball has a definite loss.
-/

namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} {P : Finset (Plane K)}

theorem mirror_ball_card (f : Plane K → ℤᵐ⁰) (x : Plane K) (r : ℤᵐ⁰) :
    (ball (P.image mirror) f (mirror x) r).card = (ball P (f ∘ mirror) x r).card := by
  unfold ball
  rw [filter_image,card_image_of_injective _ mirror_involutive.injective]
  simp only [Function.comp_apply,mirror_sub]

theorem Quantile.reflect {f : Plane K → ℤᵐ⁰} {m : ℕ} {r : ℤᵐ⁰}
    (a : Quantile (P.image mirror) f m r) : Quantile P (f ∘ mirror) m r := by
  have card : (P.image mirror).card = P.card :=
    card_image_of_injective _ mirror_involutive.injective
  constructor
  · obtain ⟨z,hz,h⟩ := a.1
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [card,mirror_ball_card] at h
    exact ⟨x,hx,h⟩
  intro t ht x hx
  have h := a.2 t ht _ (mem_image_of_mem mirror hx)
  rwa [card,mirror_ball_card] at h

private theorem intersect_loss {A B : Finset (Plane K)} {k l : ℕ} (hk : 2*k ≤ l)
    (ha : A ⊆ P) (hb : B ⊆ P) (u : (P.card - A.card) * l ≤ P.card)
    (v : (P.card - B.card) * l ≤ P.card) :
    (P.card - (A ∩ B).card) * k ≤ P.card := by
  have loss : P.card - (A ∩ B).card ≤ P.card - A.card + (P.card - B.card) := by
    have := card_union_add_card_inter A B
    have := card_le_card (union_subset ha hb)
    omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ = (P.card - (A ∩ B).card) * (2*k) := by ring
    _ ≤ (P.card - A.card + (P.card - B.card)) * l := Nat.mul_le_mul loss hk
    _ ≤ 2 * P.card := by rw [add_mul,two_mul]; exact Nat.add_le_add u v

variable [NumberField (complexField K)]

theorem window_fit {m k l : ℕ} (p : Prime K) (hn : 3 ≤ P.card)
    (hm : 2 ≤ m) (hk : 2*k ≤ l) {r s : ℤᵐ⁰}
    (a : Quantile P (radius p) m r) (a' : Quantile P (radius p) l r)
    (b : Quantile (P.image mirror) (radius p) m s)
    (b' : Quantile (P.image mirror) (radius p) l s) : Fit P p m k := by
  have hn' : 3 ≤ (P.image mirror).card := by
    rwa [card_image_of_injective _ mirror_involutive.injective]
  have hr := quantile_pos p hn hm a
  have hs := quantile_pos p hn' hm b
  obtain ⟨x,_,hx⟩ := a'.1
  obtain ⟨y,_,hy⟩ := b'.reflect.1
  exact ⟨x,y,r,s,hr,hs,intersect_loss hk (filter_subset _ _) (filter_subset _ _) hx hy,
    a.open_loss hr,b.reflect.open_loss hs⟩

#print axioms window_fit

end Erdos657.Lower.LocalSites
