import RichIncidence

/-!
# Comparisons with bounded multiplicity and a prescribed set of matches

The two source points are distinct. The source and target populations
can coincide and the two matches use the same arbitrary subset L.
-/
noncomputable section
namespace Erdos657.Geometry
open Finset Nr Nr.Sw Nr.Sw.Mt Nr.Dv Nr.DG Nr.Cr Nr.Cr.Tr
open Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open scoped Classical ComplexConjugate

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {C m : ℕ}
  {L : Finset (Plane K × Plane K)} {D : Finset ℝ} {S : Finset (Quad K)}

theorem spin_unit {p : Quad K} (hp : p ∈ cycles P P) (hne : p.1.1 ≠ p.1.2) :
    UN (motion (spin p)) := by
  have e := (mem_filter.mp hp).2
  have he : Heron.sq (p.2.1-p.2.2) = Heron.sq (p.1.2-p.1.1) := by
    unfold len at e
    rw [e]
    simp only [Heron.sq,Prod.fst_sub,Prod.snd_sub]
    ring
  have hh : ‖(complexCode (p.2.1-p.2.2)).val‖ = ‖(complexCode (p.1.2-p.1.1)).val‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [complexCode_sq,complexCode_sq,he]
  have hh' : (complexCode (p.1.2-p.1.1)).val ≠ 0 := fun H =>
    complexCode_ne_zero (sub_ne_zero.mpr hne.symm) (Subtype.ext H)
  change ‖(complexCode (p.2.1-p.2.2)).val / (complexCode (p.1.2-p.1.1)).val‖ = 1
  rw [norm_div,hh,div_self (norm_ne_zero_iff.mpr hh')]

def Matches (S : Finset (Quad K)) (L : Finset (Plane K × Plane K)) : Prop :=
  ∀ p ∈ S, p.1.1 ≠ p.1.2 ∧ (p.1.1,p.2.2) ∈ L ∧ (p.1.2,p.2.1) ∈ L

theorem motion_count (data : Dt (pop P) D P.card C)
    (hr : RB (pop P) m) (ht : Th (pop P) m) (hm : 3 ≤ m)
    (sub : L ⊆ P ×ˢ P) (size : L.card ≤ (2*m)^2) (hs : S ⊆ cycles P P)
    (h : Matches S L) :
    ((S.image spin) \ lost P m).card ≤ 2*1016868*L.card*(2*m) := by
  let A := (L.image (fun p => (embed p.1,embed p.2))) \ omitted (pop P) m
  have hl : A.card ≤ L.card := (card_le_card sdiff_subset).trans card_image_le
  have incl : A ⊆ pop P ×ˢ pop P := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_sdiff.mp hz).1
    obtain ⟨hx,hy⟩ := mem_product.mp (sub hp)
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩
  let F := (S.image spin) \ lost P m
  have unit : ∀ g ∈ F.image motion, UN g := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_sdiff.mp hg).1
    exact spin_unit (hs hp) (h p hp).1
  have rich : ∀ g ∈ F.image motion, 2 ≤ (Sl.Ht id A g).card := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
    obtain ⟨hg,good⟩ := mem_sdiff.mp hg
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hg
    obtain ⟨ne,hp₁,hp₂⟩ := h p hp
    obtain ⟨hx,hz⟩ := mem_product.mp (sub hp₁)
    obtain ⟨hy,hw⟩ := mem_product.mp (sub hp₂)
    obtain ⟨h₁,h₂⟩ := spin_hits p ne
    have ht' : spin p ∈ turns P P := mem_image_of_mem _ (hs hp)
    have u := spin_unit (hs hp) ne
    have a : (embed p.1.1,embed p.2.2) ∈ A := by
      refine mem_sdiff.mpr ⟨mem_image.mpr ⟨_,hp₁,rfl⟩,fun bad => ?_⟩
      exact good (mem_filter.mpr ⟨ht',u,_,hx,_,hz,bad,h₁,_,hy,ne,_,hw,h₂⟩)
    have b : (embed p.1.2,embed p.2.1) ∈ A := by
      refine mem_sdiff.mpr ⟨mem_image.mpr ⟨_,hp₂,rfl⟩,fun bad => ?_⟩
      exact good (mem_filter.mpr ⟨ht',u,_,hy,_,hw,bad,h₂,_,hx,ne.symm,_,hz,h₁⟩)
    exact one_lt_card.mpr ⟨_,mem_filter.mpr ⟨a,at_image h₁⟩,
      _,mem_filter.mpr ⟨b,at_image h₂⟩,fun e => ne (embed_injective (congrArg Prod.fst e))⟩
  have count := two_rich data hr ht hm incl (fun _ hz => (mem_sdiff.mp hz).2)
    (hl.trans size) unit rich
  rw [card_image_of_injective _ motion_injective] at count
  exact count.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl))


private theorem scale {n k : ℕ} (hk : 0 < k) (hn : 3*k ≤ n) :
    ∃ m : ℕ, 3 ≤ m ∧ n ≤ k*m ∧ k*m ≤ 2*n := by
  have h := (Nat.le_div_iff_mul_le hk).mpr hn
  have h' := Nat.mod_add_div n k
  have h'' := Nat.mod_lt n hk
  exact ⟨n / k + 1,by omega, by rw [mul_add,mul_one]; omega,
    by rw [mul_add,mul_one]; omega⟩

def Multiplicity (S : Finset (Quad K)) (H : ℕ) : Prop :=
  ∀ g : Turn K, (S.filter fun p => spin p = g).card ≤ H

theorem Multiplicity.mono {H : ℕ} {T : Finset (Quad K)}
    (h : Multiplicity S H) (ht : T ⊆ S) : Multiplicity T H :=
  fun g => (card_le_card (filter_subset_filter _ ht)).trans (h g)

theorem Multiplicity.bound {H : ℕ} (h : Multiplicity S H) :
    S.card ≤ H * (S.image spin).card := by
  have hi : Set.MapsTo spin (S : Set (Quad K)) (S.image spin) :=
    fun _ hp => mem_image_of_mem _ hp
  rw [card_eq_sum_card_fiberwise hi,mul_comm,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun g _ => h g

/-- A uniform |L|^(3/2) bound plus a freely chosen error. -/
theorem localized (C W : ℕ) (hw : 0 < W) :
    ∃ n₀ : ℕ, ∀ K : Subfield ℝ, ∀ P : Finset (Plane K),
    n₀ ≤ P.card → Proper P → (distances P).card ≤ C * P.card →
    ∀ L ⊆ P ×ˢ P, ∀ S ⊆ cycles P P, Matches S L → ∀ H : ℕ, Multiplicity S H →
    W * S.card ≤ H * (8134945 * P.card^3 + 4067472 * W * L.card * Nat.sqrt L.card) := by
  obtain ⟨n₀,hclean⟩ := Filter.eventually_atTop.1 (eventual_clean (C+1) W W hw)
  refine ⟨max n₀ (3*W),?_⟩
  intro K P hn hp hd L sub S hs h H mult
  obtain ⟨hn₀,hk⟩ := max_le_iff.mp hn
  obtain ⟨D,data⟩ := pop_data hp hd (by omega)
  obtain ⟨r,hr,hl,hh⟩ := scale hw hk
  let m := r + Nat.sqrt L.card
  have hm : 3 ≤ m := by unfold m; omega
  obtain ⟨reg,thin,he⟩ := hclean P.card hn₀ _ _ data m
    (hl.trans (Nat.mul_le_mul_left W (by unfold m; omega)))
  have size : L.card ≤ (2*m)^2 := (Nat.lt_succ_sqrt' L.card).le.trans
    (Nat.pow_le_pow_left (by unfold m; omega) 2)
  have count := motion_count data reg thin hm sub size hs h
  have loss : W * (lost P m).card ≤ P.card^3 := by
    calc
      _ ≤ W * ((omitted (pop P) m).card * P.card) := Nat.mul_le_mul_left _ (lost_count hp m)
      _ ≤ P.card^2 * P.card := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ he
      _ = _ := by ring
  have prod : W*r * L.card ≤ 2*P.card * P.card^2 :=
    Nat.mul_le_mul hh (by simpa only [card_product,sq] using card_le_card sub)
  have splits : (S.image spin).card ≤ ((S.image spin) \ lost P m).card + (lost P m).card := by
    exact card_le_card_sdiff_add_card
  refine (Nat.mul_le_mul_left W mult.bound).trans ?_
  rw [mul_left_comm W H]
  apply Nat.mul_le_mul_left
  unfold m at count
  have tot := Nat.mul_le_mul_left W (splits.trans (Nat.add_le_add_right count _))
  linarith only [loss,prod,tot]

#print axioms localized

end Erdos657.Geometry
