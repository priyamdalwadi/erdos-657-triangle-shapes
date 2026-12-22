import ShellDrop

/-! # Almost every point has enough neighbors at one common relative scale -/

noncomputable section
namespace Erdos657.Geometry.Shells
open Finset Erdos657.Packing Erdos657.Derivative Erdos657.Lower Erdos657.Lower.LocalSites
open Erdos657.Reduction Erdos657.Shapes Erdos657.Geometry.Residues Erdos657.Geometry.Tube
open scoped Classical

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)} {X Y : Plane K → ℂ}
  {σ : complexField K →+* ℂ} {s t : Vec} {o x y z : Plane K}
  {M N I C H J D : ℕ} {r d δ B η ε : ℝ}
  {a b τ : ℝ} {e : Plane K} {n : ℕ}
  {T : Finset (Plane K)} {A : Finset (Plane K × ℝ)} {p q : Plane K × ℝ}


structure Trial (C I H D : ℕ) (f : ℕ → ℝ) (m : ℕ) where
  K : Subfield ℝ
  P : Finset (Plane K)
  U : Finset (Plane K)
  V : Finset (Plane K)
  σ : complexField K →+* ℂ
  s : Vec
  t : Vec
  o : Plane K
  e : Plane K
  a : ℝ
  b : ℝ
  d : ℝ
  T : Finset (Plane K)
  win : Window C I m (1/((m:ℝ)+1)) P U V σ s t o e a b d
  bad : ¬ Typical (horizontal σ s t) (vertical σ s t) P U T f I H D m

variable {f : ℕ → ℝ}

theorem typical_scale (C I H D : ℕ) (hf : ∀ i, 0 < f i) (dec : Antitone f) :
    ∃ M n : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ {K : Subfield ℝ} {P U V : Finset (Plane K)}
      {σ : complexField K →+* ℂ} {s t : Vec} {o e : Plane K} {a b d : ℝ},
      Window C I n η P U V σ s t o e a b d →
      ∀ T, Typical (horizontal σ s t) (vertical σ s t) P U T f I H D M := by
  suffices ∃ m, ¬ Nonempty (Trial C I H D f m) by
    obtain ⟨m,none⟩ := this
    refine ⟨m,m,1/((m:ℝ)+1),by positivity,?_⟩
    intro K P U V σ s t o e a b d w T
    by_contra bad
    exact none ⟨⟨K,P,U,V,σ,s,t,o,e,a,b,d,T,w,bad⟩⟩
  by_contra! all
  let p (m) := Classical.choice (all m)
  let X (m) := horizontal (p m).σ (p m).s (p m).t
  let Y (m) := vertical (p m).σ (p m).s (p m).t
  let E (m i : ℕ) := energyAt (X m) (Y m) (p m).P (p m).U (p m).T (f i)
  have bound (m i) : 0 ≤ E m i ∧ E m i ≤ 1 := by
    apply energy_in_unit _ (p m).win.left
    exact fun x => card_le_card (ball_subset.trans (p m).win.left)
  obtain ⟨F,get⟩ := simultaneous_drop E bound margin margin_pos
  obtain ⟨N,n,η,hη,test⟩ := local_drop C I H D hf dec F
  obtain ⟨q,hq⟩ := exists_nat_gt (1/η)
  obtain ⟨i,hi,m,hm,drop⟩ := get (N+n+q)
  have inv : 1/((m:ℝ)+1) ≤ η := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    have h : (q:ℝ) ≤ m := by exact_mod_cast (show q ≤ m by omega)
    exact (div_le_iff₀ hη).mp (by linarith only [hq,h])
  have w := (p m).win
  have win := w.reduce (N := n) (by omega) inv (Subset.refl _) w.mass le_rfl
  apply (p m).bad
  intro ts ne size
  exact ⟨i,hm,test win _ ts ne size i (by omega) (fun j hj => drop j (by omega))⟩

#print axioms typical_scale
end Erdos657.Geometry.Shells
