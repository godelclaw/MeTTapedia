import Mettapedia.Combinatorics.WitnessRigidity.ExceptionalCell

/-!
# Saturation of the lower layer over any field

For a pivot of size m at least three, lower-layer coefficients
requiring m+1 deletions are redundant for signed tables below
twice minimum weight, even taken all together.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  {f g h u v : Finset ι → K} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable [DecidableEq K]

theorem cell_max (p : Pivot f Y) (small : weight f < 2 * 2^Y.card) (hy : y ⊆ Y) :
    (cell f Y y).card ≤ 2^Y.card ∧ ((cell f Y y).card = 2^Y.card →
      ∀ z ⊆ Y, z ≠ y → (cell f Y z).card ≤ 1) := by
  have iy := mem_powerset.mpr hy
  let C := Y.powerset.erase y
  let w := fun z => (cell f Y z).card
  have b (z) (hz : z ∈ C) : 1 ≤ w z :=
    card_pos.mpr (p.nonempty (mem_powerset.mp (mem_erase.mp hz).2))
  have a : ∑ _ ∈ C, 1 = 2^Y.card - 1 := by simp [C,card_erase_of_mem iy]
  have s : (cell f Y y).card + ∑ z ∈ C, w z = weight f :=
    (add_sum_erase _ w iy).trans (sum_cell_card f Y)
  have := sum_le_sum b
  refine ⟨by omega,fun he z hz n => ?_⟩
  have e := (sum_eq_sum_iff_of_le b).mp (by omega)
  exact (e z (mem_erase.mpr ⟨n,mem_powerset.mpr hz⟩)).symm.le

theorem Window.local_change (data : Window Y Y.card (Y.card+2) f g)
    (p : Pivot f Y) (q : Pivot g Y)
    (u : weight f < 2 * 2^Y.card) (v : weight g < 2 * 2^Y.card)
    (hx : x ∩ Y = y) (ne : f x ≠ g x) :
    (cell f Y y).card = 2^Y.card ∧ (cell g Y y).card = 2^Y.card ∧
      (cell f Y y ∩ cell g Y y).card = 0 := by
  have hy : y ⊆ Y := hx ▸ inter_subset_right (s₁ := x) (s₂ := Y)
  have d : Window Y Y.card (Y.card+2) (f-g) 0 := by
    intro T a b
    simpa only [face,Pi.sub_apply,sum_sub_distrib,Pi.zero_apply,sum_const_zero] using
      sub_eq_zero.mpr (data T a b)
  have t := d.cell_order (by rw [pow_add]; have := diff_le f g; omega) hy
  have w := t.minimum (weight_pos.mpr ⟨x,by simp [piece,hx,sub_eq_zero,ne]⟩)
  rw [piece_weight,pow_succ'] at w
  have sub : cell (f-g) Y y ⊆ cell f Y y ∪ cell g Y y := by
    intro z hz
    obtain ⟨a,b⟩ := mem_cell.mp hz
    by_cases h : f z = 0
    · exact mem_union_right _ (mem_cell.mpr ⟨fun k => a (by simp [h,k]),b⟩)
    exact mem_union_left _ (mem_cell.mpr ⟨h,b⟩)
  have := card_union_add_card_inter (cell f Y y) (cell g Y y)
  have := card_le_card sub
  have := (cell_max p u hy).1
  have := (cell_max q v hy).1
  omega

theorem Window.saturated (data : Window Y Y.card (Y.card+2) f g)
    (p : Pivot f Y) (q : Pivot g Y) (big : 3 ≤ Y.card)
    (u : weight f < 2 * 2^Y.card) (v : weight g < 2 * 2^Y.card) : f = g := by
  funext x
  by_contra n
  let y := x ∩ Y
  have hy : y ⊆ Y := inter_subset_right
  obtain ⟨a,b,c⟩ := data.local_change p q u v (show x ∩ Y = y from rfl) n
  have e := (cell_max p u hy).2 a
  have same (z) (t : z ∩ Y ≠ y) : f z = g z := by
    by_contra ne
    have := (data.local_change p q u v rfl ne).1
    have := e _ inter_subset_right t
    have := Nat.pow_le_pow_right (by decide : 0 < 2) big
    omega
  obtain ⟨o,ho,ho'⟩ := common_hit p q big hy a b e same
  have := card_pos.mpr (show (cell f Y y ∩ cell g Y y).Nonempty from
    ⟨o,mem_inter.mpr ⟨ho,ho'⟩⟩)
  omega

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
