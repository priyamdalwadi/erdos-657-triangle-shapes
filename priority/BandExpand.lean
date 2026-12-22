import BandExtract
import BandOrient

/-!
# A strip of fixed positive mass expands to a majority

Once the two horizontal scales are fixed, the required relative
precision is uniform in the width of the strip. We restrict the
points outside to a single quadrant of residual values.
-/

noncomputable section
namespace Erdos657.Geometry.Bands
open Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {X : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {g : Turn K} {p : Quad K}
  {M C H J D : ℕ} {r d δ B η ε : ℝ}


variable {Z : Plane K → ℂ} {a : Plane K → Plane K}
  {S : Finset (Plane K)} {b c u : ℂ} {x y : Plane K}

variable {U V : Finset (Plane K)} {h τ : ℝ} {I : ℕ}


set_option maxHeartbeats 1150000 in
theorem expand (C D : ℕ) (B d : ℝ) (hb : 0 < B) (hd : 0 < d) :
    ∃ J n : ℕ, ∀ h : ℝ, 0 < h → 4*h ≤ d →
    ∃ η τ : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < τ ∧
    ∀ K : Subfield ℝ, ∀ P S T : Finset (Plane K),
    n ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    S ⊆ P → T ⊆ P → P.card ≤ D*S.card → P.card ≤ 2*T.card →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec), s.1*s.2 ≠ 0 →
    let X := horizontal σ s t
    let Y := vertical σ s t
    let Z := transverse σ s t
    (∀ x ∈ P, ‖X x‖ ≤ B) → Sparse P X d 4 → Sparse P X h J →
    Tube.Tube P X Y 1 0 τ →
    ∀ w : ℝ, (∀ x ∈ S, ‖Z x‖ ≤ η*w) → (∀ x ∈ T, w/10 < ‖Z x‖) → False := by
  obtain ⟨I,hi,get⟩ := extract D B d hb hd
  obtain ⟨j,n,l,pairs⟩ := two_returns C I hi
  refine ⟨j+l,n+1,?_⟩
  intro h hh gap
  let F := 6+24*B/h
  have hf : 1 ≤ F := by unfold F; linarith only [show 0 ≤ 24*B/h by positivity]
  let η := 1/(10*F)
  let τ := min (h/2) (h^2/(8*B))
  have pf : 0 < F := by linarith
  refine ⟨η,τ,by unfold η; positivity,(div_le_one (by positivity)).mpr (by linarith),
    by unfold τ; positivity,?_⟩
  intro K P S T hn hp hd' hs ht sz many σ s t nz X Y Z box sp sq tube w strip high
  obtain ⟨U,su,V,sv,dis,usize,vsize,du,dv,side,far⟩ :=
    get K P S T (by omega) hs ht sz many X Z box sp
  have hu := su.trans hs
  have hv := sv.trans ht
  have ap : ApproxSquare P X h := by
    refine approx_square box tube ?_ (by simp) ?_
    · intro x _ y _ z _ f _ eq
      unfold X Y
      rw [embedded_product,embedded_product,eq]
    rw [norm_one,one_mul,mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 8*B)).mp (min_le_right _ _)
  have osc : Osc P X Y h := by
    intro x hx y hy
    have l := norm_sub_le (Y y-1*X y-0) (Y x-1*X x-0)
    have b := l.trans (add_le_add (tube _ hy) (tube _ hx))
    rw [show Y y-1*X y-0-(Y x-1*X x-0) = (Y y-Y x)-(X y-X x) by ring] at b
    exact b.trans (by linarith only [show τ ≤ h/2 from min_le_left _ _])
  have close := fun p (hp : p ∈ twinPairs U V) =>
    aligned_cross ap hh gap hu hv du dv far dis hp
  have ret := pairs K P U V (by omega) hp hd' hu hv dis usize vsize X h h hh hh
    (sparse_mono sq (by omega)) (sparse_mono sq (by omega)) close
  refine strip_incompatible nz dis hu hv hh box (fun x hx => strip x (su hx)) side ?_
    (fun p hp => near_cross nz hh gap hu hv dis osc far hp (close p hp)) ret
  intro y hy
  refine lt_of_eq_of_lt ?_ (high _ (sv hy))
  change F * (η*w) = w/10
  unfold η
  field_simp

#print axioms expand
end Erdos657.Geometry.Bands
