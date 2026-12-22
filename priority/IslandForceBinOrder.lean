import IslandForceBinPath

/-!
# Transporting the order of target children

On each source parent we count children whose candidate set reaches
the initial segment of the source score. This monotone extension also
assigns ranks to points without a match.
-/

noncomputable section
namespace Erdos657.Geometry.IslandForce
open Finset Erdos657.Packing Erdos657.Geometry.Grid Erdos657.Geometry.Tree
open scoped Classical

variable {ι α β γ : Type} {P V : Finset ι} {G : Finset γ}
  {S : γ → Finset ι} {a : γ → ι → ι} {C I : ℕ} {ε : ℝ}

namespace Bin

variable {U : Finset ι} {L i j : ℕ}
    {q : ℕ → ι → α} {f : ℕ → ι → ℝ}
    {B : ℕ → α → ι → ℤ} {D : ℕ → α → γ → ℤ} {v : ℕ → α → ι → ℝ}
    {x z y w : ι} {g : γ}

def seen (U V : Finset ι) (q : ℕ → ι → α) (B : ℕ → α → ι → ℤ)
    (D : ℕ → α → γ → ℤ) (v : ℕ → α → ι → ℝ)
    (i : ℕ) (g : γ) (l : α) (x : ι) :=
  V.filter fun y => q i y = l ∧ ∃ z, Pre U q B D (i+1) g y z ∧ v i l z ≤ v i l x

def srcOrder (U V : Finset ι) (q : ℕ → ι → α) (B : ℕ → α → ι → ℤ)
    (D : ℕ → α → γ → ℤ) (v : ℕ → α → ι → ℝ)
    (i : ℕ) (g : γ) (x : ι) : ℝ :=
  match preLabel U V q B D i g x with
  | .inl l => (seen U V q B D v i g l x).card
  | .inr _ => 0

theorem order_mono {l : α}
    (ex : preLabel U V q B D i g x = Sum.inl l)
    (ez : preLabel U V q B D i g z = Sum.inl l)
    (le : v i l x ≤ v i l z) :
    srcOrder U V q B D v i g x ≤ srcOrder U V q B D v i g z := by
  unfold srcOrder
  rw [ex,ez]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  obtain ⟨hw,qw,u,pre,h⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨hw,qw,u,pre,h.trans le⟩

theorem Strict.seen_iff (h : Strict U V q f B D v L g) (p : Plan P V q f L)
    (hi : i < L) (hy : y ∈ V) (a : Pre U q B D (i+1) g y x) :
    w ∈ seen U V q B D v i g (q i y) x ↔
      w ∈ V ∧ q i w = q i y ∧ f i w ≤ f i y ∧ ∃ z, Pre U q B D (i+1) g w z := by
  constructor
  · intro hw
    obtain ⟨hw,eq,z,b,le⟩ := mem_filter.mp hw
    exact ⟨hw,eq,le_of_not_gt fun lt => le.not_gt (h i hi y hy w hw eq.symm lt x z a b),z,b⟩
  rintro ⟨hw,eq,le,z,b⟩
  refine mem_filter.mpr ⟨hw,eq,?_⟩
  rcases le.eq_or_lt with e|lt
  · exact ⟨x,a.change p hy hw hi (p.sep i hi _ hy _ hw eq.symm e.symm),le_rfl⟩
  exact ⟨z,b,by rw [← eq]; exact (h i hi w hw y hy eq lt z x b a).le⟩

theorem Strict.order_le (h : Strict U V q f B D v L g) (p : Plan P V q f L)
    (hi : i < L) (hy : y ∈ V) (hw : w ∈ V)
    (a : Pre U q B D (i+1) g y x) (b : Pre U q B D (i+1) g w z)
    (eq : q i y = q i w) :
    f i y ≤ f i w ↔ srcOrder U V q B D v i g x ≤ srcOrder U V q B D v i g z := by
  unfold srcOrder
  rw [h.label p hi.le hy (a.down (Nat.le_succ _)),h.label p hi.le hw (b.down (Nat.le_succ _))]
  simp only [Nat.cast_le]
  constructor
  · intro le
    apply card_le_card
    intro u hu
    obtain ⟨hu,eq',l,pre⟩ := (h.seen_iff p hi hy a).mp hu
    exact (h.seen_iff p hi hw b).mpr ⟨hu,eq'.trans eq,l.trans le,pre⟩
  intro le
  by_contra! lt
  apply le.not_gt
  apply card_lt_card
  constructor
  · intro u hu
    obtain ⟨hu,eq',l,pre⟩ := (h.seen_iff p hi hw b).mp hu
    exact (h.seen_iff p hi hy a).mpr ⟨hu,eq'.trans eq.symm,l.trans lt.le,pre⟩
  intro sub
  exact lt.not_ge ((h.seen_iff p hi hw b).mp (sub
    ((h.seen_iff p hi hy a).mpr ⟨hy,rfl,le_rfl,x,a⟩))).2.2.1

theorem Strict.ordered (h : Strict U V q f B D v L g) (p : Plan P V q f L)
    (hi : i < L) :
    Ordered P (preLabel U V q B D i g) (preLabel U V q B D (i+1) g)
      (srcOrder U V q B D v i g) := by
  have both (x z : ι)
      (eq : preLabel U V q B D (i+1) g x = preLabel U V q B D (i+1) g z) :
      preLabel U V q B D i g x = preLabel U V q B D i g z ∧
      srcOrder U V q B D v i g x = srcOrder U V q B D v i g z := by
    by_cases ok : ∃ y ∈ V, Pre U q B D (i+1) g y x
    · obtain ⟨y,hy,a⟩ := ok
      have b := (h.cell_iff p hi hy a).mp eq.symm
      exact ⟨(h.cell_iff p hi.le hy (b.down (Nat.le_succ _))).mpr (a.down (Nat.le_succ _)),
        le_antisymm ((h.order_le p hi hy hy a b rfl).mp le_rfl)
          ((h.order_le p hi hy hy b a rfl).mp le_rfl)⟩
    unfold preLabel at eq
    rw [dite_eq_right ok] at eq
    split at eq
    · contradiction
    have e := Sum.inr.inj eq
    rw [e]
    exact ⟨rfl,rfl⟩
  exact ⟨fun x _ z _ e => (both x z e).1,fun x _ z _ e => (both x z e).2⟩

theorem Strict.sync (h : Strict U V q f B D v L g) (p : Plan P V q f L)
    (hi : i < L) (tv : ∀ x ∈ S g, a g x ∈ V)
    (match_bins : ∀ x ∈ S g, Pre U q B D L g (a g x) x) :
    Sync (S g) (a g) (q i) (f i) (preLabel U V q B D i g) (srcOrder U V q B D v i g) := by
  intro x hx z hz
  have xy := match_bins x hx
  have zw := match_bins z hz
  have eq : q i (a g z) = q i (a g x) ↔
      preLabel U V q B D i g z = preLabel U V q B D i g x := by
    rw [h.label p hi.le (tv _ hx) (xy.down hi.le),h.label p hi.le (tv _ hz) (zw.down hi.le),
      Sum.inl.injEq]
  exact ⟨eq,fun e => h.order_le p hi (tv _ hz) (tv _ hx) (zw.down hi) (xy.down hi) (eq.mpr e)⟩

#print axioms Strict.ordered
#print axioms Strict.sync
end Bin
end Erdos657.Geometry.IslandForce
