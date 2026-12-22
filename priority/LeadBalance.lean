import LeadOutside
import LeadUnion

/-!
# Removing outlying sites simultaneously within a group of primes
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes
open scoped Classical WithZero

variable {K : Subfield ℝ} {P T : Finset (Plane K)} {C J L : ℕ}

variable {m k H : ℕ} {U : Finset (Plane K)}

theorem spread_kept {f : Plane K → ℤᵐ⁰} {r : ℤᵐ⁰} (hr : 0 < r)
    (sub : U ⊆ P) (loss : (P.card - U.card) * (2*m) ≤ P.card)
    (upper : ∀ x ∈ U, ∀ y ∈ U, f (y-x) ≤ r)
    (low : ∀ x ∈ P, P.card < (P.card - (P.filter fun y => f (y-x) < r).card) * m) :
    SpreadAt U f r (2*m) := by
  refine ⟨hr,upper,?_⟩
  intro x hx
  let B := P.filter fun y => f (y-x) < r
  let A := U.filter fun y => f (y-x) = r
  have s : U ⊆ A ∪ B := by
    intro y hy
    rcases (upper x hx y hy).eq_or_lt with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨sub hy,h⟩)
  have h₁ := (card_le_card s).trans (card_union_le _ _)
  have h₂ : P.card - B.card ≤ P.card - U.card + A.card := by omega
  have h₃ : P.card < (P.card - U.card + A.card)*m :=
    lt_of_lt_of_le (low x (sub hx)) (Nat.mul_le_mul_right m h₂)
  change U.card ≤ A.card * (2*m)
  linarith only [card_le_card sub,h₃,loss]

variable [NumberField (complexField K)]

def outliers (P : Finset (Plane K)) (m k : ℕ) :=
  P.filter fun x => ∃ p : Prime K, Lost P p m k x

theorem outlier_bound (hn : 0 < P.card) (hp : Proper P) (hd : (distances P).card ≤ C * P.card)
    (hm : 0 < m) (hk : 2*m ≤ k) (h₁ : 4*(C+1)*(2*m)^2 ≤ k)
    (h₂ : 2*(C+1)*(2*m)*H ≤ k) : (outliers P m k).card * H ≤ P.card := by
  have hl : (allLabels P).card ≤ (C+1) * P.card := by
    rw [allLabels,add_mul,one_mul]
    exact (card_insert_le _ _).trans (Nat.add_le_add hd hn)
  have h : (outliers P m k).card * k ≤ 2*(C+1)*(2*m)*P.card := by
    apply lead_union P _ (rowSet P) _ hn hl (by positivity) h₁
    rintro x hx ⟨p,hh⟩
    exact lost_witness p hp hk hx hh
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2*(C+1)*(2*m))
  exact le_trans (by ring_nf; exact le_rfl : 2*(C+1)*(2*m)*((outliers P m k).card*H) ≤
    (outliers P m k).card*(2*(C+1)*(2*m)*H)) ((Nat.mul_le_mul_left _ h₂).trans h)

theorem Fit.kept {p : Prime K} (fit : Fit P p m k)
    (loss : (outliers P m k).card * (2*m) ≤ P.card) :
    Balanced (P \ outliers P m k) p (2*m) := by
  obtain ⟨a,b,r,s,hr,hs,small,h₁,h₂⟩ := fit
  let U := P \ outliers P m k
  have sub : U ⊆ P := sdiff_subset
  have good : U ⊆ paired P p a b r s := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    by_contra h
    exact hn (mem_filter.mpr ⟨hx,p,a,b,r,s,hr,hs,small,h₁,h₂,h⟩)
  have e := card_sdiff_add_card_eq_card (show outliers P m k ⊆ P from filter_subset _ _)
  have low : (P.card-U.card)*(2*m) ≤ P.card := by
    rw [show P.card-U.card = (outliers P m k).card by unfold U; omega]
    exact loss
  exact ⟨⟨r,spread_kept hr sub low (fun _ hx _ hy => (ultra_radius p).diameter
    (mem_inter.mp (good hy)).1 (mem_inter.mp (good hx)).1) h₁⟩,
    ⟨s,spread_kept hs sub low (fun _ hx _ hy => (ultra_mirror p).diameter
    (mem_inter.mp (good hy)).2 (mem_inter.mp (good hx)).2) h₂⟩⟩

theorem Balanced.mono {p : Prime K} (h : Balanced P p m) (le : m ≤ k) : Balanced P p k := by
  have lift (f : Plane K → ℤᵐ⁰) (h : ∃ r, SpreadAt P f r m) : ∃ r, SpreadAt P f r k := by
    obtain ⟨r,hr,up,lo⟩ := h
    exact ⟨r,hr,up,fun x hx => (lo x hx).trans (Nat.mul_le_mul_left _ le)⟩
  exact ⟨lift _ h.1,lift _ h.2⟩

#print axioms outlier_bound
#print axioms Fit.kept

end Erdos657.Lower.LocalSites
