import TubeCase
import TubeSupport

/-!
# Restricting the graph estimate to the two finite cases

The case split is proved. A bound against arbitrarily thin tubes on the
specified samples is still needed.
-/

noncomputable section
namespace Erdos657.Geometry.Tube
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {C N J W : ℕ}
  {S : Finset (Quad K)} {X : Plane K → ℂ} {r : ℝ}


open Erdos657.Core

def Distributed (P : Finset (Plane K)) (X : Plane K → ℂ) (r : ℝ) (C H : ℕ) :=
  ∀ (α : Type) (q : Plane K → α), (P.image q).card ≤ H →
    P.card^3 ≤ 32*C * (regular P X r q C H).card

theorem refine_case {d : ℝ} {H I : ℕ} (hp : Proper P) (hH : 0 < H)
    (h : Case P X d r C (H^2) J I) :
    Islands P X d r I ∨ (Sparse P X r J ∧ Distributed P X r C H) := by
  rcases h with h|⟨sp,large⟩
  · exact Or.inl h
  exact Or.inr ⟨sp,fun _ q cells => regular_size hp hH cells large⟩

def RestrictedExclusion : Prop :=
  ∀ C : ℕ, ∀ B : ℝ, 0 < B → ∀ d : ℝ, 0 < d →
    ∃ H J : ℕ, 0 < H ∧ ∀ I : ℕ, ∃ r : ℝ, 0 < r ∧ ∃ n : ℕ, ∃ τ : ℝ, 0 < τ ∧
    ∀ P : Finset Core.Point,
    n ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ G ⊆ P, 7*P.card ≤ 8*G.card → ∀ o e : G, e ≠ o →
    let Q := array o e
    ∀ (f : Core.Image Q) (s t : Vec), s.1*s.2 ≠ 0 →
    let A := row Q f s t
    ∀ T : Finset G, G.card ≤ 2*T.card → Charts.InBox T A B → Charts.Axes T A B →
    ∀ σ : complexField (realField Q) →+* ℂ,
      (∀ i, horizontal σ s t (sites Q i) = (A i).1 ∧ vertical σ s t (sites Q i) = (A i).2) →
      (Islands (T.image (sites Q)) (horizontal σ s t) d r I ∨
        (Sparse (T.image (sites Q)) (horizontal σ s t) r J ∧
         Distributed (T.image (sites Q)) (horizontal σ s t) r (C*3) H)) →
      ∀ a b : ℂ, ∃ i ∈ T, τ ≤ ‖(A i).2-a*(A i).1-b‖

theorem graph_of_restricted (h : RestrictedExclusion) : Charts.GraphExclusion := by
  intro C B hb
  obtain ⟨d,hd,cases⟩ := chart_case C B hb
  obtain ⟨H,J,hH,ex⟩ := h C B hb d hd
  obtain ⟨I,n,crit⟩ := cases (H^2) J
  obtain ⟨r,hr,m,τ,hτ,bound⟩ := ex I
  obtain ⟨δ,hδ,cert⟩ := crit r hr
  let u := min δ τ
  have hu : 0 < u := lt_min hδ hτ
  refine ⟨max n m,(u^2)⁻¹,by positivity,?_⟩
  intro P hn hp hd G sub large o e he Q f s t nz A T size box ax a b
  obtain ⟨hn,hm⟩ := max_le_iff.mp hn
  have pt : ∃ i ∈ T, u ≤ ‖(A i).2-a*(A i).1-b‖ := by
    by_contra! small
    obtain ⟨σ,eq,alt⟩ := cert P hn hp hd G sub large o e he f s t T size box ax a b
      (fun i hi => (small i hi).le.trans (min_le_left _ _))
    obtain ⟨_,hp',_,_⟩ := Charts.sites_data sub hp he
    have prop := Residues.sub_proper hp' (image_mono (sites Q) (subset_univ T))
    obtain ⟨i,hi,lo⟩ := bound P hm hp hd G sub large o e he f s t nz T size box ax σ eq
      (refine_case prop hH alt) a b
    exact (small i hi).not_ge ((min_le_right _ _).trans lo)
  obtain ⟨i,hi,lo⟩ := pt
  refine ⟨i,hi,?_⟩
  rw [← div_eq_inv_mul,one_le_div (by positivity : 0 < u^2)]
  exact pow_le_pow_left₀ hu.le lo 2

#print axioms graph_of_restricted
end Erdos657.Geometry.Tube
