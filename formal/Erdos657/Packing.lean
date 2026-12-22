import Erdos657.PackingCost
import Erdos657.PackingLabels
import Erdos657.PackingMotion

/-!
# Uniform packing from a bound for a two-coordinate interaction

The input concerns one collection of normalized images with small
absolute Gram masses after subtracting the column means. It requires
no spread condition, covering conclusion, atlas or infinitesimal rigidity.
-/
namespace Erdos657.Packing
open Finset Derivative
open scoped Classical
noncomputable section

def Admits {ι : Type} (Q : ι → Core.Point) (U : Finset ι) (R : ℝ) (X : ι → Vec) : Prop :=
  Core.Normalized U R X ∧ ∃ (f : Core.Image Q) (s t : Vec), X = Core.row Q f s t

def ResidualBound : Prop :=
  ∀ C : ℕ, ∀ R η : ℝ, 0 < R → 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ,
    ∀ P : Finset Core.Point, n₀ ≤ P.card → Reduction.Proper P →
    (Shapes.distances P).card ≤ C * P.card →
    ∀ G ⊆ P, 7 * P.card ≤ 8 * G.card → ∀ o e : G, e ≠ o →
    ∀ U : Finset G, 8 * Uᶜ.card < G.card →
    ∀ I : Finset (G → Vec), (∀ X ∈ I, Admits (Core.array o e) U R X) →
    mass U I (noise I first) ≤ ε * I.card * (U.card : ℝ)^2 →
    mass U I (noise I second) ≤ ε * I.card * (U.card : ℝ)^2 →
    mixed U I first second ≤ η * I.card * (U.card : ℝ)^2

private theorem mono_R {ι : Type} {U : Finset ι} {X : ι → Vec} {R S : ℝ}
    (h : Core.Normalized U R X) (hrs : R ≤ S) : Core.Normalized U S X :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun i hi =>
    ⟨((h.2.2.2.2 i hi).1.trans hrs),((h.2.2.2.2 i hi).2.trans hrs)⟩⟩

private theorem two_coordinates {R ε : ℝ} (hr : 0 < R) (he : 0 < ε) :
    ∃ N : ℕ, ∀ {ι : Type} (U : Finset ι) (S : Finset (ι → Vec)), U.Nonempty → N ≤ S.card →
      (∀ X ∈ S, Core.Normalized U R X) →
      ∃ I ⊆ S, 2 ≤ I.card ∧ mass U I (noise I first) ≤ ε * I.card * (U.card : ℝ)^2 ∧
        mass U I (noise I second) ≤ ε * I.card * (U.card : ℝ)^2 := by
  obtain ⟨N,h⟩ := extract (univ : Finset Bool) hr he (show 0 < 2 by decide)
  refine ⟨N,?_⟩
  intro ι U S hu hs hn
  let f : Bool → (ι → Vec) → ι → ℂ := fun b => if b then first else second
  have hf : ∀ b ∈ (univ : Finset Bool), ∀ X ∈ S, ∀ x ∈ U, ‖f b X x‖ ≤ R := by
    intro b _ X hx x h
    cases b
    · exact ((hn X hx).2.2.2.2 x h).2
    · exact ((hn X hx).2.2.2.2 x h).1
  obtain ⟨I,hI,hi,hm⟩ := h U S f hu hs hf
  exact ⟨I,hI,hi,hm true (mem_univ _),hm false (mem_univ _)⟩

theorem packing_of_residual (res : ResidualBound) : Core.Packing := by
  intro C r δ hδ
  let R := max r 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let τ := δ / 256
  have ht : 0 < τ := by unfold τ; positivity
  have hB : 0 < budget R τ := by unfold budget; positivity
  let L := ((2*C+1 : ℕ) : ℝ)
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨e₀,he₀,n₀,hres⟩ := res C R (τ / budget R τ) hR (by positivity)
  let ε := min e₀ (τ ^ 2 / (16 * L ^ 2 * R ^ 6))
  have he : 0 < ε := by unfold ε; positivity
  have hε : 16 * L ^ 2 * R ^ 6 * ε ≤ τ ^ 2 :=
    (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  obtain ⟨N,hN⟩ := two_coordinates hR he
  refine ⟨N+1,n₀,?_⟩
  intro P hn hp hd G hg hsize o e heo U hu
  obtain ⟨hu',D,d,hc,hd',pin,hw⟩ := labels hp hd hg hsize heo hu
  let A := Admits (Core.array o e) U R
  have bad : ∀ S : Finset (G → Vec), S.card = N+1 → (∀ X ∈ S, A X) → ¬ Spread U (δ/4) S := by
    intro S hs ha hs'
    obtain ⟨I,hI,hi,h₁,h₂⟩ := hN U S hu' (by omega) (fun X hx => (ha X hx).1)
    have hnorm : ∀ X ∈ I, A X := fun X hx => ha X (hI hx)
    have e' : ε * I.card * (U.card : ℝ)^2 ≤ e₀ * I.card * (U.card : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Nat.cast_nonneg _)) (sq_nonneg _)
    have hm := hres P hn hp hd G hg hsize o e heo U hu I hnorm (h₁.trans e') (h₂.trans e')
    have hc' : (D.card : ℝ) ≤ L * U.card := by unfold L; exact_mod_cast hc
    apply no_spread hu' hi hd' pin hc' hR ht he hε (fun X hx => (hnorm X hx).1) _ h₁ h₂ hm
    · rw [show 64 * τ = δ/4 by unfold τ; ring]
      exact fun X hx Y hy => hs' X (hI hx) Y (hI hy)
    intro X hx
    obtain ⟨hn',f,s,t,rfl⟩ := hnorm X hx
    exact hw f s t hn'
  obtain ⟨bin,hbin⟩ := bins_of_no_spread hδ (Nat.succ_pos N) bad
  refine ⟨bin,?_⟩
  intro f g s t a b X Y hx hy
  exact hbin X Y ⟨mono_R hx (le_max_left _ _),f,s,t,rfl⟩
    ⟨mono_R hy (le_max_left _ _),g,a,b,rfl⟩

end
end Erdos657.Packing
