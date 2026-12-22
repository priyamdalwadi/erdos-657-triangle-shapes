import TubePairs

/-!
# A second large disk from one crowded disk

Count the pins seeing a common squared length into the first disk.
The approximate square identity then gives only two possible disks
for these pins.
-/

noncomputable section
namespace Erdos657.Geometry.Tube
open Finset Erdos657.Lower Erdos657.Lower.LocalSites Erdos657.Reduction Erdos657.Shapes
open scoped Classical

variable {K : Subfield ℝ} {P U V : Finset (Plane K)} {X : Plane K → ℂ}
  {C J M : ℕ} {d r : ℝ}

def Islands (P : Finset (Plane K)) (X : Plane K → ℂ) (d r : ℝ) (M : ℕ) : Prop :=
  ∃ x ∈ P, ∃ y ∈ P, d ≤ ‖X y - X x‖ ∧
    P.card ≤ M * (P.filter fun z => ‖X z - X x‖ ≤ 10*r).card ∧
    P.card ≤ M * (P.filter fun z => ‖X z - X y‖ ≤ 10*r).card

def Apart (P : Finset (Plane K)) (X : Plane K → ℂ) (d : ℝ) (M : ℕ) : Prop :=
  ∀ x ∈ P, P.card ≤ M * (P.filter fun y => d ≤ ‖X y - X x‖).card

theorem island_pins (hp : Proper P) (hd : (distances P).card ≤ C*P.card) (hn : 0 < P.card)
    (su : U ⊆ P) (sv : V ⊆ P) (hu : P.card ≤ J * U.card) (hv : P.card ≤ M * V.card) :
    ∃ S ⊆ V, P.card ≤ J*M*(C+1)*S.card ∧
      ∃ t : K, ∀ y ∈ S, ∃ z ∈ U, lengthLabel y z = t := by
  let E := V ×ˢ U
  let f (p : Plane K × Plane K) := lengthLabel p.1 p.2
  let F (t : K) := E.filter fun p => f p = t
  have maps : Set.MapsTo f E (allLabels P) := by
    intro p h
    obtain ⟨a,b⟩ := mem_product.mp h
    exact label_mem (sv a) (su b)
  obtain ⟨t,_,ht⟩ := exists_max_image (allLabels P) (fun t => (F t).card)
    ⟨0,mem_insert_self _ _⟩
  have size : E.card ≤ (C+1)*P.card*(F t).card := by
    have hl : (allLabels P).card ≤ (C+1)*P.card := by
      rw [add_mul,one_mul]
      exact (card_insert_le _ _).trans (Nat.add_le_add hd hn)
    calc
      E.card = ∑ p ∈ E, (1 : ℕ) := by simp
      _ = ∑ a ∈ allLabels P, (F a).card := by
        rw [← sum_fiberwise_of_maps_to maps]
        simp [F]
      _ ≤ ∑ _a ∈ allLabels P, (F t).card := sum_le_sum ht
      _ = (allLabels P).card * (F t).card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hl
  refine ⟨(F t).image Prod.fst,?_,?_,t,?_⟩
  · intro x hx
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp hp').1).1
  · have inj : Set.InjOn Prod.fst (F t : Set (Plane K × Plane K)) := by
      rintro ⟨x,y⟩ h ⟨z,w⟩ h' (e : x = z)
      subst z
      obtain ⟨h,hf⟩ := mem_filter.mp h
      obtain ⟨h',hf'⟩ := mem_filter.mp h'
      obtain ⟨hx,hy⟩ := mem_product.mp h
      have hw := (mem_product.mp h').2
      exact Prod.ext rfl (proper_label hp x (sv hx) (su hy) (su hw) (hf.trans hf'.symm))
    rw [card_image_of_injOn inj]
    apply Nat.le_of_mul_le_mul_right _ hn
    calc
      _ ≤ J * U.card * (M * V.card) := Nat.mul_le_mul hu hv
      _ = J * M * E.card := by rw [show E = V ×ˢ U from rfl,card_product]; ring
      _ ≤ J*M*((C+1)*P.card*(F t).card) := Nat.mul_le_mul_left _ size
      _ = _ := by ring
  · intro y hy
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hy
    obtain ⟨he,hf⟩ := mem_filter.mp hp'
    exact ⟨p.2,(mem_product.mp he).2,hf⟩

private theorem two_disks {a b x : ℂ} (hr : 0 < r)
    (hs : ‖(x-a)^2-b^2‖ ≤ r^2) (ha : ‖a‖ ≤ 4*r) :
    ‖x - b‖ ≤ 5*r ∨ ‖x - (-b)‖ ≤ 5*r := by
  rw [sq_sub_sq,norm_mul,sq] at hs
  have cap (t : ℂ) (h : ‖x-a-t‖ ≤ r) : ‖x-t‖ ≤ 5*r := by
    rw [show x-t = (x-a-t)+a by ring]
    exact (norm_add_le _ _).trans ((add_le_add h ha).trans_eq (by ring))
  by_cases h : ‖x-a-b‖ ≤ r
  · exact Or.inl (cap _ h)
  refine Or.inr (cap _ ?_)
  rw [sub_neg_eq_add]
  by_contra! bad
  have h' := lt_of_not_ge h
  exact hs.not_gt (mul_lt_mul bad h'.le hr (hr.trans bad).le)

private theorem disk_center {S : Finset (Plane K)} (sub : S ⊆ P) (hn : 0 < P.card)
    (sz : P.card ≤ J * S.card) {a b : ℂ}
    (disk : ∀ y ∈ S, ‖X y-a‖ ≤ 5*r ∨ ‖X y-b‖ ≤ 5*r) :
    ∃ y ∈ S, P.card ≤ 2*J*(P.filter fun z => ‖X z-X y‖ ≤ 10*r).card := by
  let F (t : ℂ) := S.filter fun y => ‖X y-t‖ ≤ 5*r
  have cover : S ⊆ F a ∪ F b := by
    intro y hy
    rcases disk y hy with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hy,h⟩)
  have sum := (card_le_card cover).trans (card_union_le _ _)
  have ex : ∃ t, S.card ≤ 2*(F t).card := by
    rcases le_total (F a).card (F b).card with h|h
    · exact ⟨b,by omega⟩
    exact ⟨a,by omega⟩
  obtain ⟨t,ht⟩ := ex
  have mass : P.card ≤ 2*J*(F t).card :=
    sz.trans ((Nat.mul_le_mul_left J ht).trans_eq (by ring))
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (hn.trans_le mass))
  obtain ⟨hy,hyt⟩ := mem_filter.mp hy
  refine ⟨y,hy,mass.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro z hz
  obtain ⟨hz,hzt⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨sub hz,?_⟩
  rw [← sub_sub_sub_cancel_right (X z) (X y) t]
  exact (norm_sub_le _ _).trans ((add_le_add hzt hyt).trans_eq (by ring))

theorem islands (hp : Proper P) (hd : (distances P).card ≤ C*P.card) (hn : 0 < P.card)
    (ap : ApproxSquare P X r) (sp : ¬ Sparse P X r J) (hr : 0 < r) (sep : Apart P X d M) :
    Islands P X d r (J+2*(J*M*(C+1))) := by
  unfold Sparse at sp
  push Not at sp
  obtain ⟨o,ho,hs⟩ := sp
  obtain ⟨S,sv,sz,t,ht⟩ := island_pins hp hd hn (filter_subset _ _) (filter_subset _ _)
    hs.le (sep o ho)
  obtain ⟨w,hw⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (hn.trans_le sz))
  obtain ⟨v,hv,ev⟩ := ht w hw
  let b := X w-X v
  have sub := sv.trans (filter_subset _ _)
  have disks (y) (hy : y ∈ S) :
      ‖X y-(X o+b)‖ ≤ 5*r ∨ ‖X y-(X o+ -b)‖ ≤ 5*r := by
    obtain ⟨z,hz,ez⟩ := ht y hy
    obtain ⟨hz,hzo⟩ := mem_filter.mp hz
    have eq := ap _ (sub hy) _ hz _ (sub hw) _ (mem_filter.mp hv).1 (ez.trans ev.symm)
    rw [← sub_sub,← sub_sub]
    apply two_disks (a := X z-X o) hr _ hzo
    rwa [sub_sub_sub_cancel_right]
  obtain ⟨y,hy,hy'⟩ := disk_center sub hn sz disks
  refine ⟨o,ho,y,sub hy,(mem_filter.mp (sv hy)).2,?_,
    hy'.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))⟩
  refine hs.le.trans (Nat.mul_le_mul (Nat.le_add_right _ _) (card_le_card ?_))
  intro z hz
  obtain ⟨hz,ez⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,ez.trans (by linarith)⟩

#print axioms islands
end Erdos657.Geometry.Tube
