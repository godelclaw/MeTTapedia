import Mettapedia.Combinatorics.WitnessRigidity.HalfPartition

/-!
# The exceptional budget just below three times minimum

The potentially missing coefficient would force a balanced
partition of a minimum word. The exceptional pivot fibre would
correct it at one point, contradicting quadratic balance.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}
variable {r : ℕ}
variable {B : ℕ}

open Spin

theorem twice_cell (p : Pivot f Y) (small : weight f < 3 * 2^Y.card) (hy : y ⊆ Y) :
    (cell f Y y).card ≤ 2^(Y.card+1) ∧ ((cell f Y y).card = 2^(Y.card+1) →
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
  rw [pow_succ]
  refine ⟨by omega,fun he z hz n => ?_⟩
  have e := (sum_eq_sum_iff_of_le b).mp (by omega)
  exact (e z (mem_erase.mpr ⟨n,mem_powerset.mpr hz⟩)).symm.le

theorem corrected_fibre (p : Pivot f Y) (big : 3 ≤ Y.card) (hy : y ⊆ Y)
    (single : ∀ z ⊆ Y, z ≠ y → (cell f Y z).card ≤ 1) :
    ∃ o : Finset ι, Vanishes
      (fun x => piece f Y y x - if o = x then face f Y y else 0) Y.card := by
  have off (x) (hx : f x ≠ 0) (n : x ∩ Y ≠ y) (i : ι) :
      bit F i x = predict f Y i x := by
    rw [predict_eq (y := x ∩ Y) rfl]
    have w := single _ inter_subset_right n
    exact (p.predict_of_constant inter_subset_right i
      (fun z hz => by rw [card_le_one_iff.mp w hz (mem_cell.mpr ⟨hx,rfl⟩)])).symm
  obtain ⟨o,ho⟩ := predicted_point p big hy off
  have aff : AffineOnSupport f (collapse Y y o) := by
    intro i
    refine ⟨_,p.predict_linear i,fun x hx => ?_⟩
    by_cases n : x ∩ Y = y
    · rw [predict_eq n]
      simp [collapse,n,ho]
    simpa [collapse,n] using off x hx n i
  exact ⟨o,by simpa only [collapse_diff] using (p.lower.sub (p.lower.transfer_on aff))⟩

theorem Window.below_three (data : Window Y (1+Y.card) (Y.card+1+2) f g)
    (p : Pivot f Y) (q : Pivot g Y) (big : 3 ≤ Y.card)
    (u : weight f < 3 * 2^Y.card) (v : weight g < 3 * 2^Y.card) : f = g := by
  funext x
  by_contra n
  let y := x ∩ Y
  have hy : y ⊆ Y := inter_subset_right
  have d : Window Y (Y.card+1) (Y.card+1+2) (f-g) 0 := by
    intro T a b
    simpa only [face,Pi.sub_apply,sum_sub_distrib,Pi.zero_apply,sum_const_zero] using
      sub_eq_zero.mpr (data T (by omega) b)
  have ord := d.cell_order (by rw [pow_add,pow_succ]; have := diff_le f g; omega) hy
  have w := ord.minimum (weight_pos.mpr ⟨x,by simp [piece,y,sub_eq_zero,n]⟩)
  rw [piece_weight,pow_succ'] at w
  have sub : cell (f-g) Y y ⊆ cell f Y y ∪ cell g Y y := by
    intro z hz
    obtain ⟨a,b⟩ := mem_cell.mp hz
    by_cases h : f z = 0
    · exact mem_union_right _ (mem_cell.mpr ⟨fun k => a (by simp [h,k]),b⟩)
    exact mem_union_left _ (mem_cell.mpr ⟨h,b⟩)
  have := card_union_add_card_inter (cell f Y y) (cell g Y y)
  have := card_le_card sub
  have := (twice_cell p u hy).1
  have := (twice_cell q v hy).1
  have c : (cell f Y y ∩ cell g Y y).card = 0 := by omega
  have sz : (cell f Y y).card = 2^(Y.card+1) := by omega
  obtain ⟨o,z⟩ := corrected_fibre p big hy ((twice_cell p u hy).2 sz)
  apply half_partition big ord (by rw [piece_weight,pow_succ']; omega)
    ((piece_weight _ _ _).trans sz) _ o _ (p.face_ne hy) z
  intro t ht
  by_cases a : t ∩ Y = y
  · have m : t ∈ cell f Y y := mem_cell.mpr ⟨by simpa [piece,a] using ht,a⟩
    have e : g t = 0 := by
      by_contra ne
      have := card_pos.mpr (show (cell f Y y ∩ cell g Y y).Nonempty from
        ⟨t,mem_inter.mpr ⟨m,mem_cell.mpr ⟨ne,a⟩⟩⟩)
      omega
    simp [piece,e]
  simp [piece,a] at ht

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
