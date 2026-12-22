import RichBudget

/-!
# Discard a small population of ordered pairs

The exceptional pairs come from large graphs of nonconformal affine
maps, direct isometries, and isometries reversing orientation.
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Nr Nr.Sw Nr.Sw.Mt Nr.Dv Nr.DG Nr.Cr Nr.Cr.Tr
open scoped Classical ComplexConjugate

variable {P Q : Finset ℂ} {D : Finset ℝ} {n C B m k : ℕ}

private theorem graph_cover {T : Type} (p : Finset T) (q : Finset ℂ)
    (S : Finset (T × ℂ)) (hs : S ⊆ p ×ˢ q)
    {A : Type} (f : A → T → ℂ) (good : A → Prop)
    (wit : ∀ z ∈ S, ∃ a, good a ∧ f a z.1 = z.2)
    (count : ∀ G : Finset A, (∀ a ∈ G, good a) → B * G.card ≤ p.card) :
    B * S.card ≤ p.card^2 := by
  choose g hg he using wit
  let G := S.attach.image fun z => g z.1 z.2
  have hG : B * G.card ≤ p.card := by
    apply count
    intro a ha
    obtain ⟨z,_,rfl⟩ := mem_image.mp ha
    exact hg _ z.property
  have hle : S.card ≤ G.card * p.card := by
    rw [← card_attach, ← card_product]
    apply card_le_card_of_injOn fun z => (g z.1 z.2,z.val.1)
    · exact fun z hz => mem_product.mpr ⟨mem_image_of_mem _ hz,(mem_product.mp (hs z.property)).1⟩
    intro x _ y _ h
    have e : g x.1 x.2 = g y.1 y.2 := congrArg Prod.fst h
    have a : x.val.1 = y.val.1 := congrArg Prod.snd h
    refine Subtype.ext (Prod.ext a ?_)
    rw [← he _ x.2, ← he _ y.2, e, a]
  rw [sq]
  exact (Nat.mul_le_mul_left B hle).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hG)

def heavy (P : Finset ℂ) (m : ℕ) (a : ℂ → ℂ) :=
  (P ×ˢ P).filter fun z => ∃ g : MC, UN g ∧ m < Cr.Ht (P.image a) P g ∧ At g (a z.1) = z.2

theorem heavy_bound (a : ℂ → ℂ) (ha : Function.Injective a) (hm : P.card ≤ k*m)
    (rich : RichAt (P.image a) P k B) : B * (heavy P m a).card ≤ P.card^2 := by
  refine graph_cover P P _ (filter_subset _ _) (fun g x => At g (a x))
    (fun g => UN g ∧ m < Cr.Ht (P.image a) P g) ?_ ?_
  · intro z hz
    obtain ⟨g,u,e,h⟩ := (mem_filter.mp hz).2
    exact ⟨g,⟨u,e⟩,h⟩
  intro G hg
  have hh := rich G (fun g h => (hg g h).1) (by
    intro g h
    rw [card_image_of_injective _ ha]
    exact hm.trans (Nat.mul_le_mul_left _ (hg g h).2.le))
  rwa [card_image_of_injective _ ha] at hh

theorem affine_bound (q : Th P m) (hn : 0 < P.card) (hm : P.card ≤ k*m)
    (hk : 2304*k^4 ≤ P.card) (hB : B*(24*k^2) ≤ P.card) :
    B * (DG.MP P m).card ≤ P.card^2 := by
  refine graph_cover P P _ (filter_subset _ _) (fun g : Mp => fun x => g x)
    (fun g => ∃ o, g.mX ∧ m < (g.g P o).card) ?_ ?_
  · intro z hz
    obtain ⟨g,o,a,b,e⟩ := (mem_filter.mp hz).2
    exact ⟨g,⟨o,a,b⟩,e⟩
  intro G hg
  exact (Nat.mul_le_mul_left _ (Sg.MX q hn hk hm hg)).trans hB


private theorem graph_prior {a : ℂ → ℂ} (g : MC)
    {A : Finset (ℂ × ℂ)} (sub : A ⊆ P ×ˢ P)
    (e : ∀ z ∈ A, At g (a z.1) = z.2) (hi : Function.Injective a)
    (u : UN g) : A.card ≤ Cr.Ht (P.image a) P g := by
  apply card_le_card_of_injOn Prod.snd
  · intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp (sub hz)
    exact mem_inter.mpr ⟨mem_image.mpr ⟨_,mem_image_of_mem _ hx,e z hz⟩,hy⟩
  intro x hx y hy he
  exact Prod.ext (hi (Mt.inj u ((e _ hx).trans (he.trans (e _ hy).symm)))) he

private theorem not_heavy {a : ℂ → ℂ} (hi : Function.Injective a) (g : MC) (u : UN g)
    {A : Finset (ℂ × ℂ)} (sub : A ⊆ P ×ˢ P)
    (e : ∀ z ∈ A, At g (a z.1) = z.2)
    (clean : ∀ z ∈ A, z ∉ heavy P m a) : A.card ≤ m := by
  by_contra! h
  obtain ⟨z,hz⟩ := card_pos.mp ((Nat.zero_le _).trans_lt h)
  have big := h.trans_le (graph_prior g sub e hi u)
  exact clean z hz (mem_filter.mpr ⟨sub hz,g,u,big,e z hz⟩)

def omitted (P : Finset ℂ) (m : ℕ) :=
  (DG.MP P m ∪ heavy P m id) ∪ heavy P m conj

theorem light_affine (p : RB P m) {L : Finset (ℂ × ℂ)}
    (sub : L ⊆ P ×ˢ P) (h : ∀ z ∈ L, z ∉ omitted P m) : LA L m := by
  refine Tr.Lo p (fun z hz => mem_sdiff.mpr
    ⟨sub hz,fun e => h z hz (mem_union_left _ (mem_union_left _ e))⟩) ?_
  intro f hf
  let A := L.filter fun z => f z.1 = z.2
  have s : A ⊆ P ×ˢ P := (filter_subset _ _).trans sub
  rcases hf with ⟨hb,ha⟩|⟨ha,hb⟩
  · refine not_heavy (a := id) Function.injective_id (f.a,f.c) ha s ?_ ?_
    · intro z hz
      have e : f z.1 = z.2 := (mem_filter.mp hz).2
      change f.a*z.1 + f.b*conj z.1 + f.c = z.2 at e
      simpa only [At,id,hb,zero_mul,add_zero] using e
    exact fun z hz hg =>
      h z (mem_filter.mp hz).1 (mem_union_left _ (mem_union_right _ hg))
  refine not_heavy (a := conj) (starRingEnd ℂ).injective (f.b,f.c) hb s ?_ ?_
  · intro z hz
    have e : f z.1 = z.2 := (mem_filter.mp hz).2
    change f.a*z.1 + f.b*conj z.1 + f.c = z.2 at e
    simpa only [At,ha,zero_mul,zero_add] using e
  exact fun z hz hg => h z (mem_filter.mp hz).1 (mem_union_right _ hg)

theorem eventual_clean (C B k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ P D, Dt P D n C →
    ∀ m : ℕ, n ≤ k*m → RB P m ∧ Th P m ∧ B * (omitted P m).card ≤ n^2 := by
  filter_upwards [few C (2*((6*k)^2)) (4*(C+1)*((6*k)^2)) (by positivity),
    few_flip C (3*B) k hk,Filter.eventually_ge_atTop (6*k),
    Filter.eventually_ge_atTop (2304*k^4),Filter.eventually_ge_atTop (3*B*(24*k^2))]
    with n rich moves hl big hB
  intro P D p m h
  obtain ⟨rb,th⟩ := regular_position p h hk hl (rich P D p P p)
  refine ⟨rb,th,?_⟩
  have hm : P.card ≤ k*m := p.iE.le.trans h
  have hn : 0 < P.card := by rw [p.iE]; omega
  have h₁ := affine_bound th hn hm (big.trans p.iE.ge) (hB.trans p.iE.ge)
  have h₂ := heavy_bound id Function.injective_id hm (moves P D p _ (p.wS Sl.ti))
  have h₃ := heavy_bound conj (starRingEnd ℂ).injective hm (moves P D p _ (p.wS Sl.tw))
  have hu : (omitted P m).card ≤ (DG.MP P m).card + (heavy P m id).card +
      (heavy P m conj).card :=
    (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl)
  rw [← p.iE]
  linarith only [h₁,h₂,h₃,Nat.mul_le_mul_left B hu]

end Erdos657.Geometry
