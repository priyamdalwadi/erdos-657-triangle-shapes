import GridJoinedCost

/-!
# Capturing a positive fraction in a graph of magnified heights

Choose all direct motions witnessing a well-separated aligned comparison.
Propagate the resulting shear bound to every other comparison of those
motions. One exceptional set works simultaneously on all partitions.
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P : Finset (Plane K)} {X : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {g : Turn K} {p : Quad K}
  {M C H J D : ℕ} {r d δ B η ε : ℝ}


variable {A : ℕ}

set_option maxHeartbeats 800000 in
theorem capture (hp : Proper P) (hn : 0 < P.card)
    (hA : 0 < A) (size : 64*(M^2*C) ≤ A) (hk : 0 < H) (hD : 0 < D) (large : 2*A^2*H ≤ D)
    (nz : s.1 ≠ 0) (pos : 0 < δ) (eta : 0 < η) (hd : 0 < d)
    (hr : 4*r ≤ d) (thin : (10*B/d)*δ ≤ r) (sh : δ ≤ r)
    (osc : Osc P (horizontal σ s t) (vertical σ s t) δ)
    (box : ∀ x ∈ P, ‖horizontal σ s t x‖ ≤ B)
    (sp : Sparse P (horizontal σ s t) r (2*D))
    (rare : D*(missed P (horizontal σ s t) r H D).card ≤ P.card^3)
    (count : P.card^3 ≤ 16*(M^2*C)*((double (H^2) (aligned P (horizontal σ s t) r)).filter
      (far (horizontal σ s t) d)).card)
    (q : Fin (2*A) → Plane K → Plane K) (lo top : Fin (2*A) → ℕ)
    (sys : System P (horizontal σ s t) ((10+10*B/d)/η) A H q lo top) :
    ∃ i, ∃ o : Plane K → Plane K,
      (∀ a ∈ P.image (q i), o a ∈ cell P (q i) a) ∧
      (1/(A:ℝ))*P.card ≤
        ((patch P (q i) (NearHeight (horizontal σ s t) (vertical σ s t) (η*δ)) o).card : ℝ) := by
  let X := horizontal σ s t
  let Y := vertical σ s t
  let G := anchors P X r d H
  let F := flips P X r H
  let E := missed P X r H D
  let I : Finset (Fin (2*A)) := univ
  have non : I.Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  have unit (g) (hg : g ∈ G) := (anchor_data hg).1
  have big (g) (hg : g ∈ G) : (H:ℝ)+1 ≤ (sites P id g).card := by
    exact_mod_cast (show H+1 ≤ _ from (anchor_data hg).2.1)
  have unit' (g) (hg : g ∈ F) := flips_unit hg
  have big' (g) (hg : g ∈ F) : (H:ℝ)+1 ≤ (sites P mirror g).card := by
    exact_mod_cast (show H+1 ≤ (sites P mirror g).card from (mem_filter.mp hg).2)
  have hh : 0 < (H:ℝ) := by positivity
  obtain ⟨sep,fine,all,small,loc⟩ := sys
  have im (i) : @image (Plane K) (Plane K) (fun a b => Classical.propDecidable (a = b)) (q i) P = P.image (q i) := by congr 1; exact Subsingleton.elim _ _
  have v : ∃ i ∈ I, ∃ o : Plane K → Plane K,
      (∀ a ∈ @image (Plane K) (Plane K) (fun a b => Classical.propDecidable (a = b)) (q i) P, o a ∈ cell P (q i) a) ∧
      (1/(A:ℝ))*P.card ≤ ((patch P (q i) (NearHeight X Y (η*δ)) o).card : ℝ) := by
    refine rank_capture (L := (10+10*B/d)/η) (q := q) (ε := 1/(A:ℝ)) hp hn unit hh big unit' big' non lo top
      (fun i _ j _ h => sep i j h) (r := fun x i => q i x)
      (fun i _ x _ y _ h => congrFun h i) X (NearHeight X Y (η*δ)) E missed_sub
      (by positivity) ?_ (fun i _ => loc i) ?_ (anchor_mass count hA size) ?_ ?_
    · intro i _
      rw [im i]
      have h := (Nat.le_mul_of_pos_left (P.image (q i)).card hA).trans (fine i)
      exact rare_weight hA ((Nat.mul_le_mul_left _ h).trans large) rare (small i)
    · intro p hp cost far
      have pa := anchor_close osc box hd hr thin hp
      obtain ⟨hc,ne,hg⟩ := mem_filter.mp hp
      obtain ⟨f,b⟩ := anchor_control osc box hd hr hg
      exact ⟨flips_cover pa cost,tube_stretch nz pos eta osc hc ne f b
        (missed_gap pa cost sp sh hD) far⟩
    · intro i _
      rw [im i,div_le_div_iff₀ hh (by positivity : (0 : ℝ) < A),one_mul,mul_comm]
      exact_mod_cast fine i
    · rw [show I.card = 2*A by simp [I]]
      apply cost_bands hA hk
      convert all using 2
      congr 1; exact Subsingleton.elim _ _
  obtain ⟨i,_,h⟩ := v
  rw [im i] at h
  exact ⟨i,h⟩

#print axioms capture
end Erdos657.Geometry.Grid
