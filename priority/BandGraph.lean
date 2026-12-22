import BandIslands

/-! # Only the separated concentrations remain in the graph input -/

noncomputable section
namespace Erdos657.Geometry.Bands

open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {X : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {g : Turn K} {p : Quad K}
  {M C H J D : ℕ} {r d δ B η ε : ℝ}


variable {Z : Plane K → ℂ} {a : Plane K → Plane K}
  {S : Finset (Plane K)} {b c u : ℂ} {x y : Plane K}

variable {U V : Finset (Plane K)} {h τ : ℝ} {I : ℕ}


theorem normalize_line (nz : s.1*s.2 ≠ 0)
    {a b : ℂ} (ha : 0 < ‖a‖) (cost : δ ≤ ‖a‖*τ)
    (thin : Tube.Tube P (horizontal σ s t) (vertical σ s t) a b δ) :
    ∃ s' t' : Vec, s'.1*s'.2 ≠ 0 ∧ horizontal σ s' t' = horizontal σ s t ∧
      Tube.Tube P (horizontal σ s' t') (vertical σ s' t') 1 0 τ := by
  have hn := norm_pos_iff.mp ha
  let s' : Vec := (s.1,s.2/a)
  let t' : Vec := (t.1,(t.2-b)/a)
  refine ⟨s',t',mul_ne_zero (left_ne_zero_of_mul nz)
    (div_ne_zero (right_ne_zero_of_mul nz) hn),rfl,?_⟩
  intro x hx
  have e : vertical σ s' t' x-1*horizontal σ s' t' x-0 =
      (vertical σ s t x-a*horizontal σ s t x-b)/a := by
    simp only [horizontal,vertical,s',t']
    field_simp
    ring
  rw [e,norm_div,div_le_iff₀ ha,mul_comm τ]
  exact (thin _ hx).trans cost

open Erdos657.Core Erdos657.Geometry.Residues

set_option maxHeartbeats 900000 in
theorem graph_of_islands (gap : IslandGap) : Charts.GraphExclusion := by
  intro C B hb
  obtain ⟨d,hd,lt,M,hm⟩ := width B hb
  obtain ⟨n,τ,ht,rule⟩ := apart_exclusion gap (C*3) M B d hb hd
  let δ := min (d/2) (d/(2*B)*τ)
  have pos : 0 < δ := by unfold δ; positivity
  refine ⟨3*(n+1),(δ^2)⁻¹,by positivity,?_⟩
  intro P hn hp hD G sub large o e he Q f s t nz A T size box ax a b
  by_contra! fail
  have narrow (x) (hx : x ∈ T) : ‖(A x).2-a*(A x).1-b‖ ≤ δ := by
    have l := fail x hx
    rw [← div_eq_inv_mul,div_lt_one (by positivity : 0 < δ^2)] at l
    exact le_of_sq_le_sq l.le pos.le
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
  have ha := slope hb hd lt (show δ ≤ d/2 from min_le_left _ _) (by omega) box ax narrow
  have hb' : ∀ i ∈ T.image Z, ‖X i‖ ≤ B := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    rw [ex]
    exact (box x hx).1
  have hthin : Tube.Tube (T.image Z) X Y a b δ := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    rw [ex,ey]
    exact narrow x hx
  have cost : δ ≤ ‖a‖*τ :=
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_right ha.le ht.le)
  obtain ⟨s',t',nz',eq,thin⟩ := normalize_line nz ((by positivity : 0 < d/(2*B)).trans ha) cost hthin
  have stop := rule _ _ (by rw [hc]; omega) (sub_proper hp' hsub) pass σ s' t' nz'
  dsimp only at stop
  rw [eq] at stop thin
  exact stop hb' (push_apart Z inj A ex hb hd lt hm box ax) thin

#print axioms graph_of_islands
end Erdos657.Geometry.Bands
