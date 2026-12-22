import Erdos657.LocalSitesOrder
import Erdos657.LocalSitesMedian
import Erdos657.LocalSitesHigh

/-!
# A single opposite-order estimate suffices

For two dense sets of sites whose first and second radii are ordered in
opposite directions, the remaining input asks for just one frequent bin
of the first radii on the first set. It is uniform in the centers.
-/

noncomputable section
namespace Erdos657.Lower.LocalSites
open Finset Erdos657.Reduction Erdos657.Shapes

variable {K : Subfield ℝ} {P U V S : Finset (Plane K)}
variable {F G : Plane K → Plane K → ℤ} {C H J : ℕ}

def Crossed (P : Finset (Plane K)) (F G : Plane K → Plane K → ℤ) (H J : ℕ) : Prop :=
  ∀ k ∈ P, ∀ l ∈ P, ∀ U ⊆ P, ∀ V ⊆ P,
    k ∉ U → k ∉ V → l ∉ U → l ∉ V → P.card ≤ H * U.card → P.card ≤ H * V.card →
    Above (fun x => F x k) U V → Above (fun x => G x l) V U →
    ∃ z : ℤ, P.card ≤ (U.filter fun x => F x k = z).card * J

def density (C H : ℕ) := 16*H + 8*levelCost C (16*H) + 1

def loss (C H J : ℕ) := 16 * density C H + J + 1

private theorem erase_cost (n h s t : ℕ) (hn : 4*h ≤ n) (hs : n < s*h)
    (ht : s ≤ t+2) : n ≤ 2*h*t := by
  have hh := Nat.mul_le_mul_right h ht
  linarith only [hh,hs,hn]

private theorem small_fibers {W : Finset (Plane K)} {a : Plane K → ℤ}
    (hs : W ⊆ S) (h : ∀ z, (S.filter fun x => a x = z).card * J < P.card)
    (hj : 0 < J) (z : ℤ) : (W.filter fun x => a x = z).card ≤ P.card / J := by
  apply (Nat.le_div_iff_mul_le hj).mpr
  exact (Nat.mul_le_mul_right J (card_le_card (filter_subset_filter _ hs))).trans (h z).le

theorem either_of_crossed (hp : Proper P) (hd : (distances P).card ≤ C * P.card)
    (s : Scale F) (r : Scale G) (h : Coupled P F G)
    (hn : loss C H J ≤ P.card) (hsize : 4*H ≤ P.card)
    (cross : Crossed P F G (density C H) J) :
    EitherPinned P F G H (loss C H J) := by
  intro k hk l hl S hs hs'
  by_contra! hbad
  let T := 16*H
  let B := levelCost C T
  let A := density C H
  let L := loss C H J
  let M := P.card / L
  have hL : 0 < L := by unfold L loss; omega
  have hm : 0 < M := Nat.div_pos hn hL
  have hp' := hL.trans_le hn
  have ht : T ≤ A := by unfold T A density; omega
  have hb : 8*B ≤ A := by unfold B T A density; omega
  have hM : 16*A*M ≤ P.card :=
    (Nat.mul_le_mul_right M (show 16*A ≤ L by unfold L loss A; omega)).trans (Nat.mul_div_le _ _)
  have big (X : Finset (Plane K)) (hx : P.card ≤ A*X.card) : 16*M ≤ X.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < A by unfold A density; omega)
    rw [show A*(16*M) = 16*A*M by ring]
    exact hM.trans hx
  let R := (S.erase k).erase l
  have rs : R ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have rk : k ∉ R := fun e => notMem_erase _ _ (mem_of_mem_erase e)
  have rl : l ∉ R := notMem_erase _ _
  have hr : P.card ≤ 2*H*R.card := by
    apply erase_cost _ _ S.card _ hsize hs'
    have cut (W : Finset (Plane K)) (i : Plane K) : W.card ≤ (W.erase i).card + 1 := by
      by_cases hi : i ∈ W
      · exact (card_erase_add_one hi).symm.le
      simp [hi]
    have e := cut S k
    have g := cut (S.erase k) l
    unfold R
    omega
  let a (x : Plane K) := F x k
  let b (x : Plane K) := G x l
  have fa : ∀ z, (R.filter fun x => a x = z).card ≤ M :=
    small_fibers rs (fun z => (hbad z).1) hL
  have fb : ∀ z, (R.filter fun x => b x = z).card ≤ M :=
    small_fibers rs (fun z => (hbad z).2) hL
  have ht' : 2*H ≤ A := by unfold T at ht; omega
  have opp (X Y : Finset (Plane K)) (hx : X ⊆ R) (hy : Y ⊆ R)
      (h₁ : P.card ≤ A*X.card) (h₂ : P.card ≤ A*Y.card) (ha : Above a X Y)
      (hg : ∀ i ∈ X, ∀ j ∈ Y, b i + 2 < b j) : False := by
    obtain ⟨z,hz⟩ := cross k hk l hl X (hx.trans (rs.trans hs)) Y (hy.trans (rs.trans hs))
      (fun e => rk (hx e)) (fun e => rk (hy e)) (fun e => rl (hx e)) (fun e => rl (hy e))
      h₁ h₂ ha (fun j hj i hi => hg i hi j hj)
    exact (hbad z).1.not_ge (hz.trans (Nat.mul_le_mul
      (card_le_card (filter_subset_filter _ (hx.trans rs))) (by unfold loss; omega)))
  obtain ⟨X,hx,Y,hy,h₁,h₂,ha,hb'⟩ :=
    median_split hm (big R (hr.trans (Nat.mul_le_mul_right _ ht'))) fa fb
  have step {i : ℕ} (e : R.card ≤ 8*i) : P.card ≤ T*i := by
    exact hr.trans ((Nat.mul_le_mul_left _ e).trans (le_of_eq (by unfold T; ring)))
  rcases hb' with hsame | hrev
  · obtain ⟨W,hw,hw',he⟩ := aligned_level hp hd hp' s r h
      (hx.trans (rs.trans hs)) (hy.trans (rs.trans hs)) (step h₁) (step h₂)
      (fun e => rk (hx e)) (fun e => rk (hy e)) (fun e => rl (hx e)) (fun e => rl (hy e))
      ha hsame
    have wr := hw.trans hx
    have hh : B ≤ A := by omega
    have fw := small_fibers (a := a) (P := P) (wr.trans rs) (fun z => (hbad z).1) hL
    obtain ⟨X',hx',Y',hy',u,v,ha',hb''⟩ := median_split_constant (a := a) (b := b)
      hm (big W (hw'.trans (Nat.mul_le_mul_right _ hh))) fw he
    have size {i : ℕ} (hi : W.card ≤ 8*i) : P.card ≤ A*i := by
      calc
        _ ≤ B*(8*i) := hw'.trans (Nat.mul_le_mul_left _ hi)
        _ = (8*B)*i := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hb
    exact opp X' Y' (hx'.trans wr) (hy'.trans wr) (size u) (size v) ha' hb''
  exact opp X Y hx hy ((step h₁).trans (Nat.mul_le_mul_right _ ht))
    ((step h₂).trans (Nat.mul_le_mul_right _ ht)) ha hrev

variable [NumberField (complexField K)]

def CrossedAll (P : Finset (Plane K)) (H J : ℕ) : Prop :=
  (∀ σ, Crossed P (primary (infiniteBin σ)) (secondary (infiniteBin σ)) H J) ∧
   ∀ p, Crossed P (primary (finiteBin p)) (secondary (finiteBin p)) H J

def CrossedInput : Prop :=
  ∀ C b H : ℕ, ∃ J n₀ : ℕ,
    ∀ K : Subfield ℝ, ∀ hK : DegreeAtMost K b, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    let _ : NumberField (complexField K) := complexField_numberField hK
    CrossedAll P H J

theorem dual_of_crossed (cross : CrossedInput) : DualInput := by
  intro C b H
  obtain ⟨J,n,h⟩ := cross C b (density C H)
  refine ⟨loss C H J,n+loss C H J+4*H,?_⟩
  intro K hK P hn hp hd
  let _ : NumberField (complexField K) := complexField_numberField hK
  have h' := h K hK P (by omega) hp hd
  exact ⟨fun σ => either_of_crossed hp hd (scale_infinite σ)
     (secondary_scale (f := infiniteBin σ) (scale_infinite σ))
     (coupled_infinite σ) (by omega) (by omega) (h'.1 σ),
   fun p => either_of_crossed hp hd (scale_finite p)
     (secondary_scale (f := finiteBin p) (scale_finite p))
     (coupled_finite p) (by omega) (by omega) (h'.2 p)⟩

theorem place_of_crossed (high : HighCoverInput) (cross : CrossedInput) : PlaceInput :=
  place_of_high high (dual_of_crossed cross)

end Erdos657.Lower.LocalSites
