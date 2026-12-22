import TubeChart
import AtomScale

/-!
# A concentration or motion-count obstruction to an arbitrarily thin graph

The richness cutoff and sparseness factor can be prescribed in advance.
The mass threshold for the two disks does not depend on their radius.
-/

noncomputable section
namespace Erdos657.Geometry.Tube
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {C N J W : ℕ}
  {S : Finset (Quad K)} {X : Plane K → ℂ} {r : ℝ}


open Erdos657.Core Erdos657.Geometry.Residues

def Case (P : Finset (Plane K)) (X : Plane K → ℂ) (d r : ℝ) (C H J M : ℕ) :=
  Islands P X d r M ∨
    (Sparse P X r J ∧ P.card^3 ≤ 16*C * (double H (aligned P X r)).card)

theorem case_of_square (C H J M : ℕ) :
    ∃ I n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ X : Plane K → ℂ, ∀ d r, 0 < r → Apart P X d M →
    ApproxSquare P X r → Case P X d r C H J I := by
  obtain ⟨k,n,high⟩ := double_lower C H
  refine ⟨J+k+2*((J+k)*M*(C+1)),n+1,?_⟩
  intro K P hn hp hd X d r hr sep ap
  by_cases h : Sparse P X r (J+k)
  · exact Or.inr ⟨sparse_mono h (by omega),high K P (by omega) hp hd X r hr
      (sparse_mono h (by omega)) ap⟩
  exact Or.inl (islands hp hd (by omega) ap h hr sep)

theorem chart_case (C : ℕ) (B : ℝ) (hb : 0 < B) :
    ∃ d : ℝ, 0 < d ∧ ∀ H J : ℕ, ∃ I n₀ : ℕ, ∀ r : ℝ, 0 < r →
    ∃ δ : ℝ, 0 < δ ∧ ∀ P : Finset Core.Point,
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    ∀ G ⊆ P, 7*P.card ≤ 8*G.card → ∀ o e : G, e ≠ o →
    let Q := array o e
    ∀ (f : Core.Image Q) (s t : Vec),
    let A := row Q f s t
    ∀ T : Finset G, G.card ≤ 2*T.card → Charts.InBox T A B → Charts.Axes T A B →
    ∀ a b : ℂ, (∀ x ∈ T, ‖(A x).2 - a*(A x).1 - b‖ ≤ δ) →
    ∃ σ : complexField (realField Q) →+* ℂ,
      (∀ i, horizontal σ s t (sites Q i) = (A i).1 ∧ vertical σ s t (sites Q i) = (A i).2) ∧
      Case (T.image (sites Q)) (horizontal σ s t) d r (C*3) H J I := by
  obtain ⟨d,hd,lt,M,hm⟩ := width B hb
  refine ⟨d,hd,?_⟩
  intro H J
  obtain ⟨I,n,decideCase⟩ := case_of_square (C*3) H J M
  refine ⟨I,3*(n+1),?_⟩
  intro r hr
  let δ := min (d/2) ((d/(2*B))*r^2/(8*B))
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro P hn hp hD G sub large o e he Q f s t A T size box ax a b narrow
  obtain ⟨inj,hp',card,dist⟩ := Charts.sites_data sub hp he
  obtain ⟨σ,u,v⟩ := Charts.image_extension Q f
  let Z := sites Q
  let X := horizontal σ s t
  let Y := vertical σ s t
  have ex (i) : X (Z i) = (A i).1 := by
    change s.1 * σ (complexCode (sites Q i)) + t.1 = s.1 * f (split Q i).1 + t.1
    rw [u]
  have ey (i) : Y (Z i) = (A i).2 := by
    change s.2 * σ (complexCode (mirror (sites Q i))) + t.2 = s.2 * f (split Q i).2 + t.2
    rw [v]
  refine ⟨σ,fun i => ⟨ex i,ey i⟩,?_⟩
  have hsub : T.image Z ⊆ univ.image Z := image_mono Z (subset_univ _)
  have hc : (T.image Z).card = T.card := card_image_of_injective _ inj
  have pass : (distances (T.image Z)).card ≤ C*3*(T.image Z).card := by
    have h : distances (T.image Z) ⊆ distances (univ.image Z) := by
      intro c he'
      obtain ⟨ne,k⟩ := mem_erase.mp he'
      obtain ⟨p,hp'',rfl⟩ := mem_image.mp k
      exact mem_erase.mpr ⟨ne,mem_image.mpr ⟨p,product_subset_product hsub hsub hp'',rfl⟩⟩
    rw [hc,mul_assoc]
    exact (card_le_card h).trans (dist.trans (hD.trans (Nat.mul_le_mul_left _ (by omega))))
  refine decideCase _ _ (by rw [hc]; omega) (sub_proper hp' hsub) pass X d r hr
    (push_apart Z inj A ex hb hd lt hm box ax) ?_
  have ha := slope hb hd lt (show δ ≤ d/2 from min_le_left _ _) (by omega) box ax narrow
  have hb' : ∀ i ∈ T.image Z, ‖X i‖ ≤ B := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    rw [ex]
    exact (box x hx).1
  have hthin : Tube (T.image Z) X Y a b δ := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    rw [ex,ey]
    exact narrow x hx
  refine approx_square hb' hthin ?_ ((by positivity : 0 < d/(2*B)).trans ha) ?_
  · intro x _ y _ z _ w _ e
    unfold X Y
    rw [embedded_product,embedded_product,e]
  rw [mul_comm (8*B)]
  exact ((le_div_iff₀ (by positivity : 0 < 8*B)).mp (min_le_right _ _)).trans
    (mul_le_mul_of_nonneg_right ha.le (sq_nonneg _))

#print axioms chart_case

end Erdos657.Geometry.Tube
