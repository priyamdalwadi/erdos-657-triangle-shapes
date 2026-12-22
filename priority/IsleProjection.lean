import IsleZoom

/-!
# A diffuse projection in the first disk forces internal comparisons

The projection is the polarization of the split product against
the separation vector. The error scale divided by a tends to zero
with a+b, regardless of the ratio of the two radii.
-/

noncomputable section
namespace Erdos657.Geometry.Tube
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open Erdos657.Geometry.Residues Erdos657.Derivative
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {X Y : Plane K → ℂ}
  {D : ℕ} {a b : ℝ} {o e : Plane K}

def projection (X Y : Plane K → ℂ) (o e x : Plane K) :=
  X x * (Y e-Y o) + Y x * (X e-X o)

theorem projection_clump (du : Disk X Y U o a) (ha : 0 < a)
    (hu : U ⊆ P) (hn : 0 < P.card) (u : Clump P U (pinned X Y U o e) (4*a*b) D) :
    ¬ Sparse U (projection X Y o e) (a*(a+9*b)) (D+1) := by
  intro sp
  obtain ⟨A,sa,sz,diam⟩ := u
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (hn.trans_le sz))
  have m (x) (hx : x ∈ A) : ‖wedge X Y x o‖ ≤ a*a := by
    unfold wedge
    rw [norm_mul]
    exact mul_le_mul (du x (sa hx)).1 (du x (sa hx)).2 (norm_nonneg _) ha.le
  have bound := sp z (sa hz)
  have h : (D+1)*A.card ≤ U.card := by
    refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans bound
    intro x hx
    refine mem_filter.mpr ⟨sa hx,?_⟩
    have e' := diam x hx z hz
    simp only [pinned,sa hx,sa hz,ite_true] at e'
    have q := (norm_sub_le _ _).trans (add_le_add (m x hx) (m z hz))
    have law : projection X Y o e x - projection X Y o e z =
        (wedge X Y x o - wedge X Y z o) - (wedge X Y x e - wedge X Y z e) := by
      unfold projection wedge
      ring
    rw [law]
    exact (norm_sub_le _ _).trans ((add_le_add q e').trans (by nlinarith))
  rw [add_mul,one_mul] at h
  have pos := card_pos.mpr (show A.Nonempty from ⟨z,hz⟩)
  have le := card_le_card hu
  omega

theorem isle_diffuse (C I : ℕ) :
    ∃ J n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P U V : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C*P.card →
    U ⊆ P → V ⊆ P → Disjoint U V → P.card ≤ I*U.card → P.card ≤ I*V.card →
    ∀ (σ : complexField K →+* ℂ) (s t : Vec) (o e : Plane K) (a b d : ℝ),
    let X := horizontal σ s t
    let Y := vertical σ s t
    0 < a → 0 < b → Disk X Y U o a → Disk X Y V e b →
    d+a+b ≤ ‖X e-X o‖ → d+a+b ≤ ‖Y e-Y o‖ →
    Sparse U (projection X Y o e) (a*(a+9*b)) J →
    P.card^3 ≤ 16*I^8*C^2 * (slow U X Y d (2*(a+b))).card := by
  let M := 2*(I^4*C)
  obtain ⟨D,n,h⟩ := cross_alternative C I (2*M)
  refine ⟨D+1,n+1,?_⟩
  intro K P U V hn hp hd hu hv dis su sv σ s t o e a b d X Y ha hb du dv dx dy sp
  have prod (x) (_ : x ∈ P) (y) (_ : y ∈ P) (z) (_ : z ∈ P) (w) (_ : w ∈ P)
      (eq : len (x,y) = len (z,w)) : wedge X Y x y = wedge X Y z w := by
    unfold wedge X Y
    rw [embedded_product,embedded_product,eq]
  rcases h K P U V (by omega) hp hd hu hv dis su sv (pinned X Y U o e) (4*a*b)
    (by positivity) (fun _ p => pinned_shift hu hv dis du dv prod p) with h|h
  · exact (projection_clump du ha hu (by omega) h.1 sp).elim
  have ret := cross_return (D := M) hp hu hv dis h
  rw [show 4*M^2 = 16*I^8*C^2 by unfold M; ring] at ret
  refine ret.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro q hq
  obtain ⟨p,ne,_⟩ := mem_filter.mp hq
  obtain ⟨act,act'⟩ := tracks σ s t
  exact mem_filter.mpr ⟨p,ne,
    sliding dis act (fun x h => (du x h).1) (fun y h => (dv y h).1) dx hq,
    sliding dis act' (fun x h => (du x h).2) (fun y h => (dv y h).2) dy hq⟩

#print axioms isle_diffuse
end Erdos657.Geometry.Tube
