import IslandForceBinOrder

/-!
# Predicting ranks from a source and a target parent

The predictor never uses a length label. All source sites in the same
parent as a given match can be recognized by equality of bin values
with the given source, along the known target path.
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

def prefixTag (U : Finset ι) (q : ℕ → ι → α) (B : ℕ → α → ι → ℤ)
    (i : ℕ) (y x : ι) : Prop × (ℕ → Option ℤ) :=
  (x ∈ U,fun j => if j ≤ i then some (B j (q j y) x) else none)

theorem Pre.prefix_iff (a : Pre U q B D i g y x) :
    prefixTag U q B i y z = prefixTag U q B i y x ↔ Pre U q B D i g y z := by
  constructor
  · intro e
    have zmem : z ∈ U := (show (z ∈ U) = (x ∈ U) from congrArg Prod.fst e).mpr a.1
    refine ⟨zmem,?_⟩
    intro j hj
    have k := congrFun (congrArg Prod.snd e) j
    simpa only [prefixTag,hj,ite_true,Option.some.injEq,a.2 j hj] using k
  intro h
  refine Prod.ext (propext ⟨fun _ => a.1,fun _ => h.1⟩) ?_
  funext j
  by_cases hj : j ≤ i
  · simp only [prefixTag,hj,ite_true,a.2 j hj,h.2 j hj]
  simp only [prefixTag,hj,ite_false]

def predict (P U V : Finset ι) (q : ℕ → ι → α) (B : ℕ → α → ι → ℤ)
    (v : ℕ → α → ι → ℝ) (i : ℕ) (x : ι) (l : α) : ℝ :=
  if h : ∃ y ∈ V, q i y = l then
    frac P (prefixTag U q B i h.choose) (v i l) x
  else 0

theorem Strict.predict_eq (h : Strict U V q f B D v L g) (p : Plan P V q f L)
    (hi : i ≤ L) (hy : y ∈ V) (a : Pre U q B D i g y x) :
    predict P U V q B v i x (q i y) =
      frac P (preLabel U V q B D i g) (v i (q i y)) x := by
  have yes : ∃ w ∈ V, q i w = q i y := ⟨y,hy,rfl⟩
  have hw := yes.choose_spec.1
  have b := a.change p hy hw hi yes.choose_spec.2.symm
  have e : cell P (prefixTag U q B i yes.choose) (prefixTag U q B i yes.choose x) =
      cell P (preLabel U V q B D i g) (preLabel U V q B D i g x) := by
    ext z
    rw [mem_cell,mem_cell,b.prefix_iff,h.cell_iff p hi hw b]
  simp only [predict,dite_eq_left yes,frac,initial,e]

theorem local_bracket {r : ι → β} {F W : ι → ℝ}
    (hx : x ∈ P)
    (ord : ∀ z ∈ P, r z = r x → (W z ≤ W x → F z ≤ F x) ∧ (W x ≤ W z → F x ≤ F z)) :
    frac P r W x ≤ frac P r F x ∧ 1 - frac P r W x ≤ frac P r (-F) x := by
  have l (U V : ι → ℝ) (m : ∀ z ∈ P, r z = r x → U z ≤ U x → V z ≤ V x) :
      frac P r U x ≤ frac P r V x := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    refine card_le_card fun y hy => ?_
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,m _ (mem_cell.mp hy).1 (mem_cell.mp hy).2 e⟩
  refine ⟨l W F (fun z hz h => (ord z hz h).1),le_trans ?_ (l (-W) (-F) ?_)⟩
  · have eq := rank_sum hx r W
    have nn : 0 ≤ (tie P r W x).card / ((cell P r (r x)).card:ℝ) := by positivity
    linarith only [eq,nn]
  intro z hz e k
  exact neg_le_neg ((ord z hz e).2 (neg_le_neg_iff.mp k))

set_option maxHeartbeats 950000 in
theorem bin_rank (m : Family P G S a) (hn : 0 < P.card)
    (hc : G.card ≤ C * P.card) (many : P.card^2 ≤ I * ∑ g ∈ G, (S g).card)
    (p : Plan P V q f L) (tv : ∀ g ∈ G, ∀ x ∈ S g, a g x ∈ V)
    (he : 0 < ε) (small : 6*(I:ℝ)*ε ≤ 1)
    (ties : ∀ i < L, ∀ y ∈ V, ((tie P (q i) (f i) y).card:ℝ) ≤
      ε/2 * (cell P (q i) (q i y)).card)
    (strict : ∀ g ∈ G, Strict U V q f B D v L g)
    (match_bins : ∀ g ∈ G, ∀ x ∈ S g, Pre U q B D L g (a g x) x) :
    (L:ℝ)*ε^2 ≤ 256*C*I^2 := by
  refine rank_bound (p := preLabel U V q B D) (u := srcOrder U V q B D v)
    m hn hc many p.sub tv (fun _ hi g hg => (strict g hg).ordered p hi)
    p.ord (fun _ hi g hg => (strict g hg).sync p hi (tv g hg) (match_bins g hg))
    he small ties (predict P U V q B v) ?_
  intro i hi g hg x hx
  have h := strict g hg
  have pre := (match_bins g hg x hx).down hi.le
  have hy := tv g hg x hx
  rw [h.predict_eq p hi.le hy pre]
  apply local_bracket (m.source g hg hx)
  intro z _ e
  have ex := h.label p hi.le hy pre
  have ez := e.trans ex
  exact ⟨order_mono ez ex,order_mono ex ez⟩

#print axioms bin_rank
end Bin
end Erdos657.Geometry.IslandForce
