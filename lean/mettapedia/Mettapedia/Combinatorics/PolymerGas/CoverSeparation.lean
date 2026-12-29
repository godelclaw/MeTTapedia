import Mettapedia.Combinatorics.PolymerGas.CoverReserve

/-!
# Separated regions in a packing reserve

Removing centers saves at least the base price per deletion. This gives
an additive lower bound on two separated regions even when the packing
terms in the price involve the whole configuration.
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

end Mettapedia.Combinatorics.PolymerGas.CoverBox.Packing.Budget
