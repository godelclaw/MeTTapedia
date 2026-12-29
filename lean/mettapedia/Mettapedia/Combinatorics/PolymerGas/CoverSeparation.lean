import Mettapedia.Combinatorics.PolymerGas.CoverReserve

/-!
# Separated regions in a packing reserve

Removing centers saves at least the base price per deletion. This gives
an additive lower bound on two separated regions even when the packing
terms in the price involve the whole configuration. Beyond the largest
packing distance and two covering radii, additivity is exact.
-/

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Mettapedia.Combinatorics.PolymerGas.CoverBox.Packing.Budget

variable {d : ℕ} {n : Fin d → ℕ} {S T H A D : Finset (Torus n)}
    (q : Budget) (b r : ℕ)

theorem deletion (h : T ⊆ S) :
    q.price b T + q.base * (S \ T).card ≤ q.price b S := by
  have hh : count b q.h T ≤ count b q.h S :=
    sum_le_sum fun _ _ => Nat.cast_le.mpr (packing_mono le_rfl h)
  have he : (T.card : ℝ) + (S \ T).card = S.card := by
    exact_mod_cast (add_comm _ _).trans (card_sdiff_add_card_eq_card h)
  unfold price
  linarith only [mul_le_mul_of_nonneg_left hh q.unit_nonneg,congrArg (q.base * ·) he,
    mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr
      (packing_mono (r := b^q.h) le_rfl h)) q.tail_nonneg]

variable [∀ i, NeZero (n i)] {f g : Torus n → ℝ}

/-- If no box meets both regions, the first retains its full reserve
and at least half the second can be added. -/
theorem separated (hf : ∀ x, 0 ≤ f x) (ha : A ⊆ H) (hd : D ⊆ H)
    (hs : ∀ x ∈ A, ∀ y ∈ D, y ∉ box (r+r) x) :
    q.reserve b r A f + q.reserve b r D f / 2 ≤ q.reserve b r H f := by
  obtain ⟨Z,hz⟩ := q.optimal b r H f
  let Y := Z.filter fun z => ∃ x ∈ A, x ∈ box r z
  have hy : Y ⊆ Z := filter_subset _ _
  have h1 : outside r A Y ⊆ outside r H Z := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_outside.mp hx
    exact mem_outside.mpr ⟨ha hx,fun z hz' h =>
      hx' z (mem_filter.mpr ⟨hz',x,hx,h⟩) h⟩
  have h2 : outside r D (Z \ Y) ⊆ outside r H Z := by
    intro y hy'
    obtain ⟨hy',hg⟩ := mem_outside.mp hy'
    refine mem_outside.mpr ⟨hd hy',fun z hz' h => hg z (mem_sdiff.mpr ⟨hz',?_⟩) h⟩
    intro he
    obtain ⟨x,hx,h'⟩ := (mem_filter.mp he).2
    exact hs x hx y hy' (CoverBox.add (CoverBox.symm h') h)
  have hu := sum_le_sum_of_subset_of_nonneg (union_subset h1 h2) (fun x _ _ => hf x)
  rw [sum_union] at hu
  · have hb := q.reserve_le b r A f Y
    have hc := q.reserve_le b r D f (Z \ Y)
    rw [hz,expense]
    unfold expense at hb hc
    linarith only [hu,hb,hc,q.deletion b hy,(q.bounds b (Z \ Y)).2,
      sum_nonneg (s := outside r D (Z \ Y)) fun x _ => hf x]
  · refine disjoint_left.mpr fun x hx hy' =>
      hs x (mem_outside.mp hx).1 x (mem_outside.mp hy').1 ?_
    exact CoverBox.center _ _

/-- On the added sites one can keep every term that is outside the
old minimizing cover, at most their entire local cost. -/
theorem extend (hg : ∀ x, 0 ≤ g x) (he : ∀ x ∈ A, g x = f x) :
    q.reserve b r H g ≤ q.reserve b r A f + ∑ x ∈ H \ A, g x := by
  obtain ⟨Z,hz⟩ := q.optimal b r A f
  have hi : outside r H Z ⊆ outside r A Z ∪ (H \ A) := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_outside.mp hx
    by_cases h : x ∈ A
    · exact mem_union_left _ (mem_outside.mpr ⟨h,hx'⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
  have hu := sum_le_sum_of_subset_of_nonneg hi (fun x _ _ => hg x)
  rw [sum_union (disjoint_left.mpr fun x hx hy =>
    (mem_sdiff.mp hy).2 (mem_outside.mp hx).1)] at hu
  have hh : ∑ x ∈ outside r A Z, g x = ∑ x ∈ outside r A Z, f x :=
    sum_congr rfl fun x hx => he x (mem_outside.mp hx).1
  refine (q.reserve_le b r H g Z).trans ?_
  rw [hz,expense,expense]
  linarith only [hu,hh]

/-- Every optimizing center has at least a base unit of local expense
available in its own box. -/
theorem supported (hf : ∀ x, 0 ≤ f x) (he : q.reserve b r H f = q.expense b r H f S)
    {z : Torus n} (hz : z ∈ S) :
    q.base ≤ ∑ x ∈ H ∩ box r z, f x := by
  have h := q.reserve_le b r H f (S.erase z)
  have hd := q.deletion b (erase_subset z S)
  rw [show S \ S.erase z = {z} by ext; simp; grind,card_singleton,Nat.cast_one,mul_one] at hd
  rw [he,expense,expense] at h
  have hi : outside r H (S.erase z) ⊆ outside r H S ∪ (H ∩ box r z) := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_outside.mp hx
    by_cases hh : x ∈ box r z
    · exact mem_union_right _ (mem_inter.mpr ⟨hx,hh⟩)
    refine mem_union_left _ (mem_outside.mpr ⟨hx,?_⟩)
    intro y hy
    rcases eq_or_ne y z with rfl|hn
    · exact hh
    · exact hx' y (mem_erase.mpr ⟨hn,hy⟩)
  have hu := sum_le_sum_of_subset_of_nonneg hi (fun x _ _ => hf x)
  rw [sum_union (disjoint_left.mpr fun x hx hy =>
    (mem_outside.mp hx).2 z hz (mem_inter.mp hy).2)] at hu
  linarith only [h,hd,hu]

omit [∀ i, NeZero (n i)] in
private theorem packing_sum {s : ℕ} (h : ∀ x ∈ S, ∀ y ∈ T, y ∉ box s x) :
    packing s (S ∪ T) = packing s S + packing s T := by
  obtain ⟨X,hx,ax,px⟩ := packed s S
  obtain ⟨Y,hy,ay,py⟩ := packed s T
  have hd : Disjoint X Y := disjoint_left.mpr fun x hi hj =>
    h x (hx hi) x (hy hj) (CoverBox.center _ _)
  have ha : Apart s (X ∪ Y) := by
    intro x hxi y hyi he
    rcases mem_union.mp hxi with hi|hi <;> rcases mem_union.mp hyi with hj|hj
    · exact ax x hi y hj he
    · exact (h x (hx hi) y (hy hj) he).elim
    · exact (h y (hx hj) x (hy hi) (CoverBox.symm he)).elim
    · exact ay x hi y hj he
  refine le_antisymm (packing_union _ _ _) ?_
  rw [← px,← py,← card_union_of_disjoint hd]
  exact ha.le (union_subset_union hx hy)

omit [∀ i, NeZero (n i)] in
theorem price_far (hb : 1 ≤ b) (h : ∀ x ∈ S, ∀ y ∈ T, y ∉ box (b^q.h) x) :
    q.price b (S ∪ T) = q.price b S + q.price b T := by
  have hd : Disjoint S T := disjoint_left.mpr fun x hi hj =>
    h x hi x hj (CoverBox.center _ _)
  have eq : count b q.h (S ∪ T) = count b q.h S + count b q.h T := by
    unfold count
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have ht := Nat.pow_le_pow_right hb (mem_range.mp hi).le
    rw [packing_sum (s := b^i) (S := S) (T := T)
      (fun x hx y hy hxy => h x hx y hy (CoverBox.mono ht _ hxy)),Nat.cast_add]
  rw [price,price,price,card_union_of_disjoint hd,eq,packing_sum h]
  push_cast
  ring

theorem reserve_union (hf : ∀ x, 0 ≤ f x) (A D : Finset (Torus n)) :
    q.reserve b r (A ∪ D) f ≤ q.reserve b r A f + q.reserve b r D f := by
  obtain ⟨X,hx⟩ := q.optimal b r A f
  obtain ⟨Y,hy⟩ := q.optimal b r D f
  have hi : outside r (A ∪ D) (X ∪ Y) ⊆ outside r A X ∪ outside r D Y := by
    intro x h
    obtain ⟨hx',hg⟩ := mem_outside.mp h
    rcases mem_union.mp hx' with ha|hd
    · exact mem_union_left _ (mem_outside.mpr ⟨ha,fun z hz => hg z (mem_union_left _ hz)⟩)
    · exact mem_union_right _ (mem_outside.mpr ⟨hd,fun z hz => hg z (mem_union_right _ hz)⟩)
  have ht := sum_le_sum_of_subset_of_nonneg hi (fun x _ _ => hf x)
  refine (q.reserve_le b r _ _ (X ∪ Y)).trans ?_
  rw [hx,hy]
  unfold expense
  have hh : (∑ x ∈ outside r A X ∪ outside r D Y, f x) +
      (∑ x ∈ outside r A X ∩ outside r D Y, f x) =
      (∑ x ∈ outside r A X, f x) + ∑ x ∈ outside r D Y, f x := sum_union_inter
  linarith only [ht,q.union b X Y,hh,
    sum_nonneg (s := outside r A X ∩ outside r D Y) fun x _ => hf x]

/-- At separation greater than the largest packing distance plus
two covering radii there is no loss at either component. -/
theorem reserve_far (hb : 1 ≤ b) (hf : ∀ x, 0 ≤ f x)
    (hs : ∀ x ∈ A, ∀ y ∈ D, y ∉ box (r + b^q.h + r) x) :
    q.reserve b r (A ∪ D) f = q.reserve b r A f + q.reserve b r D f := by
  refine le_antisymm (q.reserve_union b r hf A D) ?_
  obtain ⟨Z,hz⟩ := q.optimal b r (A ∪ D) f
  let hit (W : Finset (Torus n)) := Z.filter fun z => ∃ x ∈ W, x ∈ box r z
  have hx (W : Finset (Torus n)) (hw : W ⊆ A ∪ D) :
      outside r W (hit W) ⊆ outside r (A ∪ D) Z := by
    intro x h
    obtain ⟨hx,hx'⟩ := mem_outside.mp h
    exact mem_outside.mpr ⟨hw hx,fun z hz' h =>
      hx' z (mem_filter.mpr ⟨hz',x,hx,h⟩) h⟩
  have hp := q.price_far b (S := hit A) (T := hit D) hb (by
    intro y hy z hzt h
    obtain ⟨x,ha,hyx⟩ := (mem_filter.mp hy).2
    obtain ⟨u,hd,hzu⟩ := (mem_filter.mp hzt).2
    exact hs x ha u hd (CoverBox.add (CoverBox.add (CoverBox.symm hyx) h) hzu))
  have hl : hit A ∪ hit D ⊆ Z := union_subset (filter_subset _ _) (filter_subset _ _)
  have hm := (le_add_of_nonneg_right (mul_nonneg q.nonneg (Nat.cast_nonneg _))).trans
    (q.deletion b hl)
  rw [hp] at hm
  have hu := sum_le_sum_of_subset_of_nonneg
    (union_subset (hx A subset_union_left) (hx D subset_union_right)) (fun x _ _ => hf x)
  rw [sum_union] at hu
  · refine (add_le_add (q.reserve_le b r A f (hit A)) (q.reserve_le b r D f (hit D))).trans ?_
    rw [hz]
    unfold expense
    linarith only [hu,hm]
  · exact disjoint_left.mpr fun x ha hd =>
      hs x (mem_outside.mp ha).1 x (mem_outside.mp hd).1 (CoverBox.center _ _)

theorem reserve_empty (hf : ∀ x, 0 ≤ f x) : q.reserve b r ∅ f = 0 := by
  refine le_antisymm (by simpa using q.upper b r (∅ : Finset (Torus n)) f) ?_
  simpa using q.dual b r (∅ : Finset (Torus n)) f (w := fun _ => 0)
    (fun _ => le_rfl) (fun x _ => hf x) (fun _ => by simpa using q.nonneg)

theorem reserve_sum {ι : Type*} (hf : ∀ x, 0 ≤ f x) (W : ι → Finset (Torus n))
    (I : Finset ι) :
    q.reserve b r (I.biUnion W) f ≤ ∑ i ∈ I, q.reserve b r (W i) f := by
  induction I using Finset.induction_on with
  | empty => simp [q.reserve_empty b r hf]
  | @insert i I hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (q.reserve_union b r hf _ _).trans (add_le_add le_rfl ih)

theorem reserve_far_sum {ι : Type*} (hb : 1 ≤ b) (hf : ∀ x, 0 ≤ f x)
    (W : ι → Finset (Torus n)) (I : Finset ι)
    (hs : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j, y ∉ box (r + b^q.h + r) x) :
    q.reserve b r (I.biUnion W) f = ∑ i ∈ I, q.reserve b r (W i) f := by
  induction I using Finset.induction_on with
  | empty => simp [q.reserve_empty b r hf]
  | @insert i I hi ih =>
    rw [biUnion_insert,sum_insert hi,q.reserve_far b r hb hf]
    · rw [ih (fun u hu v hv => hs u (mem_insert_of_mem hu) v (mem_insert_of_mem hv))]
    · intro x hx y hy
      obtain ⟨j,hj,hjy⟩ := mem_biUnion.mp hy
      exact hs i (mem_insert_self _ _) j (mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj hi).symm
        x hx y hjy

end Mettapedia.Combinatorics.PolymerGas.CoverBox.Packing.Budget
