import VFlowCell

/-!
# A bounded list of measurements together with a finite code
-/
noncomputable section
namespace Erdos657.Velocity.Flux
open Finset Derivative Rigidity Perturb
open scoped Classical ComplexConjugate

variable {ι Λ : Type*} {U : Finset ι} {d : ι → ι → Λ} {D : Finset Λ}
  {X V : ι → Vec} {R κ τ B : ℝ}

variable {H G : ι → Vec} {k m L : ℕ} {M η : ℝ}

variable {Y Z W : ι → Vec} {S : Finset Λ} {A C α : ℝ}

open Core

def Coded (Q : ι → Point) (T : Finset (SplitField Q)) {J : Type} (code : Image Q → J) : Prop :=
  ∀ f g : Image Q, code f = code g → (∀ z ∈ T, f z = g z) → f = g

theorem union_code {Q : ι → Point} {J : Type} [Fintype J]
    (code : Image Q → J) (localTest : ∀ i : J, ∃ T : Finset (SplitField Q), T.card ≤ k ∧
      TrueSamples Q T ∧ ∀ f g, code f = i → code g = i → (∀ z ∈ T, f z = g z) → f = g) :
    ∃ T : Finset (SplitField Q), T.card ≤ Fintype.card J * k ∧ TrueSamples Q T ∧
      Coded Q T code := by
  choose t ht val separate using localTest
  refine ⟨univ.biUnion t,card_biUnion_le.trans ?_,?_,?_⟩
  · exact (sum_le_sum (s := univ) (fun i _ => ht i)).trans_eq
      (by rw [sum_const,card_univ,smul_eq_mul])
  · intro z hz
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hz
    exact val i z h
  intro f g e h
  exact separate (code f) f g rfl e.symm
    (fun z hz => h z (mem_biUnion.mpr ⟨_,mem_univ _,hz⟩))

theorem coded_charts (pack : Core.Packing) (charts : RegularCharts) (C : ℕ) :
    ∃ M n₀ : ℕ, ∀ P : Finset Point, n₀ ≤ P.card → Reduction.Proper P →
    (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card →
    Selection.RichRows Core.d (Selection.cutoff C P.card) G → ∀ o e : G, e ≠ o →
    let Q := Core.array o e
    ∃ T : Finset (SplitField Q), T.card ≤ M ∧ TrueSamples Q T ∧
      ∃ code : Image Q → Fin M, Coded Q T code := by
  obtain ⟨A,n₁,R,α,κ,ha,hk,get⟩ := charts C
  obtain ⟨k,δ,hδ,localize⟩ := cell_samples C R α κ ha hk
  obtain ⟨B,n₂,cover⟩ := pack C R δ hδ
  obtain ⟨n₃,line⟩ := Core.noncollinearity C
  let J := Fin A × Fin B
  let N := Fintype.card J
  refine ⟨N * k + N,n₁+n₂+n₃,?_⟩
  intro P hn hp hd G sub big rich o e he Q
  obtain ⟨U,j,s,t,hU,scale,norm,reg⟩ := get P (by omega) hp hd G sub big rich o e he
  have size (i) : 8 * (U i)ᶜ.card < G.card := by
    simpa only [Fintype.card_coe] using (hU i).1
  have anchor (i) := Core.anchored sub hp he rich (size i) (hU i).2
    (line P (by omega) hp hd G sub big o e he)
  let X (f : Image Q) := Core.row Q f (s f) (t f)
  have hpack (i) := cover P (by omega) hp hd G sub big o e he (U i) (size i)
  choose bin hbin using hpack
  let code : Image Q → J := fun f => (j f,bin (j f) (X f))
  have close (f g : Image Q) (i : Fin A) (u : Fin B) (ef : code f = (i,u)) (eg : code g = (i,u)) :
      Core.gap (U i) (X f) (X g) < δ := by
    have a : j f = i := congrArg Prod.fst ef
    have b : j g = i := congrArg Prod.fst eg
    have c : bin (j f) (X f) = bin (j g) (X g) := congrArg Prod.snd (ef.trans eg.symm)
    rw [a,b] at c
    exact hbin i f g _ _ _ _ (a ▸ norm f) (b ▸ norm g) c
  have localTest (w : J) : ∃ T : Finset (SplitField Q), T.card ≤ k ∧ TrueSamples Q T ∧
      ∀ f g, code f = w → code g = w → (∀ z ∈ T, f z = g z) → f = g := by
    by_cases h : ∃ f, code f = w
    · obtain ⟨f₀,e₀⟩ := h
      have a : j f₀ = w.1 := congrArg Prod.fst e₀
      obtain ⟨T,b,good,check⟩ := localize P hp hd G sub big o e he (U w.1) (size _) (anchor _)
        f₀ _ _ (a ▸ norm f₀) (a ▸ reg f₀)
      refine ⟨T,b,good,?_⟩
      intro f g ef eg agree
      have p : j f = w.1 := congrArg Prod.fst ef
      have q : j g = w.1 := congrArg Prod.fst eg
      exact check f g _ _ _ _ (scale f) (scale g) (p ▸ norm f) (q ▸ norm g)
        (close f₀ f w.1 w.2 e₀ ef) (close f₀ g w.1 w.2 e₀ eg) agree
    exact ⟨∅,by simp,by intro z hz; simp at hz,fun f _ ef => False.elim (h ⟨f,ef⟩)⟩
  obtain ⟨T,b,good,inj⟩ := union_code code localTest
  let ι₀ : J ↪ Fin (N*k + N) :=
    (Fintype.equivFin J).toEmbedding.trans (Fin.castLEEmb (Nat.le_add_left N (N*k)))
  exact ⟨T,b.trans (Nat.le_add_right _ _),good,fun f => ι₀ (code f),
    fun f g eq => inj f g (ι₀.injective eq)⟩

#print axioms coded_charts
end Erdos657.Velocity.Flux
