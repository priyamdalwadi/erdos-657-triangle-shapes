import AdaptiveOverlap

/-!
# Binning approximate shifts

Group the two orientations into common buckets by selecting one of
four staggered meshes. Each reversing bucket admits a bounded list
of representatives regardless of the number of nonempty buckets.
-/

noncomputable section
namespace Erdos657.Geometry.Grid
open Finset Erdos657.Packing Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P A D : Finset (Plane K)} {X : Plane K → ℂ}
  {m k C N J : ℕ} {r η L : ℝ} {R : Plane K → ℝ} {x y : Plane K}


variable {S T : Finset (Quad K)} {op : Quad K → Turn K} {f : Plane K → Plane K}
  {q : Plane K → Plane K} {B W H : ℕ} {δ u τ : ℝ}

variable {w z : Turn K → ℂ}

def Tight (A : Finset (Plane K)) (X : Plane K → ℂ) (δ : ℝ) (f : Plane K → Plane K)
    (w : Turn K → ℂ) (g : Turn K) :=
  ∀ x ∈ sites A f g, ‖X (target A f g x)-X x-w g‖ ≤ 6*δ

theorem common_mesh (pos : 0 < δ) (sub : S ⊆ aligned A X u)
    (d : ∀ g ∈ S.image spin, Tight A X δ id w g)
    (e : ∀ g ∈ S.image revSpin, Tight A X δ mirror z g) :
    ∃ b : Offset, ∃ T ⊆ S, S.card ≤ 4*T.card ∧
      ∀ p ∈ T, mesh (12*δ) b (w (spin p)) = mesh (12*δ) b (z (revSpin p)) := by
  let F (b : Offset) := S.filter fun p =>
    mesh (12*δ) b (w (spin p)) = mesh (12*δ) b (z (revSpin p))
  have incl : S ⊆ univ.biUnion F := by
    intro p hp
    have c := aligned_sub (sub hp)
    have n := distinct (sub hp)
    have a := (comparison_sites direct_action c n).1
    have l := (comparison_sites reverse_action c n).1
    have h := d _ (mem_image_of_mem _ hp) _ a
    have j := e _ (mem_image_of_mem _ hp) _ l
    rw [target_eq a (spin_hits p n).1,norm_sub_rev] at h
    rw [target_eq l (revSpin_hits p n).1] at j
    obtain ⟨b,eq⟩ := mesh_close (show 0 < 12*δ by positivity)
      ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        ((add_le_add h j).trans_eq (show 6*δ + 6*δ = 12*δ by ring)))
    exact mem_biUnion.mpr ⟨b,mem_univ _,mem_filter.mpr ⟨hp,eq⟩⟩
  obtain ⟨b,_,maxi⟩ := exists_max_image univ (fun i => (F i).card) univ_nonempty
  refine ⟨b,F b,filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
  refine ((card_le_card incl).trans card_biUnion_le).trans ?_
  have size : (univ : Finset Offset).card = 4 := by simp [Offset]
  rw [← size,← smul_eq_mul,← sum_const]
  exact sum_le_sum maxi

theorem bucket_reps (net : Net P X R η q) (rad : Radii P X m r R)
    (hη : 0 < η) (small : η ≤ 1/32) (pack : PackingLimit (1/4) B)
    (pos : 0 < δ) (fine : 54*δ ≤ η*r)
    (ne : A.Nonempty) (ap : A ⊆ P)
    (tight : ∀ g ∈ S.image revSpin, Tight A X δ mirror z g)
    (good : ∀ g ∈ S.image revSpin, Good A mirror q W H g)
    (k : ℕ) (b : Offset) :
    ∃ J : ℤ × ℤ → Finset (Turn K),
    (∀ i, J i ⊆ S.image revSpin) ∧ (∀ i, (J i).card ≤ W*k^2*B) ∧
    ∀ g ∈ S.image revSpin,
      k*((sites A mirror g).filter fun x =>
        eligible R (target A mirror) g x ∧ ¬ linked (sites A mirror) q (target A mirror)
          (J (mesh (12*δ) b (z g))) g x).card ≤ (sites A mirror g).card := by
  let F (i : ℤ × ℤ) := (S.image revSpin).filter fun g => mesh (12*δ) b (z g) = i
  have shift (i : ℤ × ℤ) : ∃ v : ℂ, ∀ g ∈ F i, ∀ x ∈ sites A mirror g,
      ‖X (target A mirror g x)-X x-v‖ ≤ η*r := by
    rcases (F i).eq_empty_or_nonempty with he|⟨h,hh⟩
    · exact ⟨0,by simp [he]⟩
    refine ⟨z h,?_⟩
    intro g hg x hx
    have d := mesh_diam (show 0 < 12*δ by positivity)
      ((mem_filter.mp hg).2.trans (mem_filter.mp hh).2.symm)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (z g) _).trans
      ((add_le_add (tight g (mem_filter.mp hg).1 x hx) d).trans (by linarith only [fine]))
  choose v close using shift
  have aux (i : ℤ × ℤ) := shifted_representatives (G := F i) (D' := sites A mirror)
    (a := target A mirror) (W := W) net rad hη small pack ne ap
    (fun g _ => sites_sub _ _ _) (fun _ _ _ hx => (target_spec hx).1)
    (fun g hg => (good g (mem_filter.mp hg).1).2) (v i) (close i) k
  choose J sub cap cov using aux
  exact ⟨J,fun i => (sub i).trans (filter_subset _ _),cap,
    fun g hg => cov _ g (mem_filter.mpr ⟨hg,rfl⟩)⟩

def divisor (C W B : ℕ) :=
  (4*(C*4)+1)*(W*(4*(C*4)+1)^2*B+1)

theorem divisor_pos (C W B : ℕ) : 0 < divisor C W B := by
  unfold divisor
  positivity

set_option maxHeartbeats 800000 in
theorem many_shared (net : Net P X R η q) (rad : Radii P X m r R)
    (hη : 0 < η) (small : η ≤ 1/32) (pack : PackingLimit (1/4) B)
    (pos : 0 < δ) (fine : 54*δ ≤ η*r)
    (ne : A.Nonempty) (ap : A ⊆ P) (hp : Proper A)
    (sub : S ⊆ aligned A X u)
    (many : A.card^3 ≤ C*S.card)
    (ok : ∀ p ∈ S, R p.1.1 ≤ R p.2.2)
    (d : ∀ g ∈ S.image spin, Tight A X δ id w g)
    (e : ∀ g ∈ S.image revSpin, Tight A X δ mirror z g)
    (good : ∀ g ∈ S.image revSpin, Good A mirror q W H g) :
    ∃ g ∈ S.image spin, ∃ h ∈ S.image revSpin,
      (sites A id g).card ≤ divisor C W B*(shared A q g h).card := by
  obtain ⟨b,T,ts,size,tags⟩ := common_mesh pos sub d e
  let k := 4*(C*4)+1
  have rev : T.image revSpin ⊆ S.image revSpin := image_mono _ ts
  have n : A.card^3 ≤ C*4*T.card :=
    many.trans ((Nat.mul_le_mul_left _ size).trans_eq (mul_assoc _ _ _).symm)
  obtain ⟨J,incl,cap,cov⟩ := bucket_reps (S := T) (W := W) (H := H) (z := z)
    net rad hη small pack pos fine ne ap
    (fun g hg => e _ (rev hg)) (fun g hg => good _ (rev hg)) k b
  obtain ⟨g,hg,h,hh,p⟩ := overlap_motion hp ne (ts.trans sub) n (Nat.lt_succ_self _)
    (fun p h => ok _ (ts h))
    (fun g => J (mesh (12*δ) b (w g))) (fun h => J (mesh (12*δ) b (z h)))
    (fun p h => congrArg J (tags p h)) (fun _ _ => incl _) (fun _ _ => cap _) cov
  exact ⟨g,image_mono _ ts hg,h,rev hh,p⟩

#print axioms many_shared
end Erdos657.Geometry.Grid
