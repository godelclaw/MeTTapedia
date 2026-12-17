import Mettapedia.Combinatorics.WitnessRigidity.ProbeLower

/-!
# A large exceptional fibre contains its predicted point

A pivot with one exceptional fibre determines a Boolean reconstruction
on every fibre once its order exceeds two. At fibre size exactly the
minimum weight, the reconstructed point must belong to that fibre.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  {f g h u v : Finset ι → K} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {o : Finset ι}


def collapse (Y y o x : Finset ι) := if x ∩ Y = y then o else x

theorem collapse_diff (f : Finset ι → K) (Y y o x : Finset ι) :
    f x - WitnessRigidity.transfer (collapse Y y o) f x =
      piece f Y y x - if o = x then face f Y y else 0 := by
  calc
    _ = WitnessRigidity.transfer id f x - WitnessRigidity.transfer (collapse Y y o) f x := by
      rw [transfer_id]
    _ = ∑ z : Finset ι, (if z = x then piece f Y y z else 0) -
        ∑ z : Finset ι, (if o = x then piece f Y y z else 0) := by
          unfold WitnessRigidity.transfer
          rw [sum_filter,sum_filter,← sum_sub_distrib,← sum_sub_distrib]
          apply sum_congr rfl
          intro z _
          by_cases h : z ∩ Y = y <;> simp [h,collapse,piece]
    _ = _ := by
      by_cases a : o = x <;> simp [a,piece,face,sum_filter]

variable [DecidableEq K]

theorem predicted_bit (p : Pivot f Y) (big : 3 ≤ Y.card) (hy : y ⊆ Y)
    (off : ∀ x, f x ≠ 0 → x ∩ Y ≠ y → ∀ i, bit K i x = predict f Y i x)
    (i : ι) : predict f Y i y = 0 ∨ predict f Y i y = 1 := by
  let L := predict f Y i
  have a : LinearForm L := p.predict_linear i
  have b := (p.lower.mul_linear a).mul_linear (a.sub (LinearForm.const 1))
  have z := b ∅ (by rw [card_empty]; omega)
  simp [face] at z
  have e : face f Y y * L y * (L y - 1) = 0 := by
    refine Eq.trans ?_ z
    unfold face
    rw [sum_mul,sum_mul,sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases h : x ∩ Y = y
    · simp [h,show L x = L y from predict_eq h _ _]
    by_cases n : f x = 0
    · simp [h,n]
    have v : bit K i x = L x := off x n h i
    rcases bit_eq_zero_or_one K i x with t|t <;> simp [h,← v,t]
  simpa only [mul_eq_zero,sub_eq_zero,p.face_ne hy,false_or] using e

theorem predicted_point (p : Pivot f Y) (big : 3 ≤ Y.card) (hy : y ⊆ Y)
    (off : ∀ x, f x ≠ 0 → x ∩ Y ≠ y → ∀ i, bit K i x = predict f Y i x) :
    ∃ o, ∀ i, bit K i o = predict f Y i y := by
  refine ⟨univ.filter fun i => predict f Y i y = 1,fun i => ?_⟩
  rcases predicted_bit p big hy off i with a|a <;> simp [bit,a]

theorem must_hit (p : Pivot f Y) (big : 3 ≤ Y.card) (hy : y ⊆ Y)
    (size : (cell f Y y).card = 2^Y.card)
    (aff : AffineOnSupport f (collapse Y y o)) : o ∈ cell f Y y := by
  by_contra absent
  let u := fun x => f x - WitnessRigidity.transfer (collapse Y y o) f x
  have v : Vanishes u Y.card := p.lower.sub (p.lower.transfer_on aff)
  have e : hits u = insert o (cell f Y y) := by
    ext x
    rw [mem_hits,mem_insert,show u x = _ from collapse_diff f Y y o x]
    by_cases h : x = o
    · have a : piece f Y y o = 0 := by
        by_cases k : o ∩ Y = y
        · have hz : f o = 0 := by simpa [mem_cell,k] using absent
          simp [piece,hz]
        simp [piece,k]
      simp [h,a,p.face_ne hy]
    by_cases c : x ∩ Y = y <;> simp [h,Ne.symm h,mem_cell,piece,c]
  have r : weight u = 2^Y.card + 1 := by
    change (hits u).card = _
    rw [e,card_insert_of_notMem absent,size]
  have := v.gap
  have := Nat.pow_le_pow_right (by decide : 0 < 2) big
  omega

theorem common_hit (p : Pivot f Y) (q : Pivot g Y) (big : 3 ≤ Y.card) (hy : y ⊆ Y)
    (size : (cell f Y y).card = 2^Y.card) (size' : (cell g Y y).card = 2^Y.card)
    (single : ∀ z ⊆ Y, z ≠ y → (cell f Y z).card ≤ 1)
    (same : ∀ x, x ∩ Y ≠ y → f x = g x) :
    ∃ o, o ∈ cell f Y y ∧ o ∈ cell g Y y := by
  have off (x) (hx : f x ≠ 0) (n : x ∩ Y ≠ y) (i : ι) :
      bit K i x = predict f Y i x := by
    rw [predict_eq (y := x ∩ Y) rfl]
    have w := single _ inter_subset_right n
    exact (p.predict_of_constant inter_subset_right i
      (fun z hz => by rw [card_le_one_iff.mp w hz (mem_cell.mpr ⟨hx,rfl⟩)])).symm
  obtain ⟨o,ho⟩ := predicted_point p big hy off
  have aff (h : Finset ι → K) (e : ∀ x, x ∩ Y ≠ y → f x = h x) :
      AffineOnSupport h (collapse Y y o) := by
    intro i
    refine ⟨_,p.predict_linear i,fun x hx => ?_⟩
    by_cases n : x ∩ Y = y
    · rw [predict_eq n]
      simp [collapse,n,ho]
    rw [← e _ n] at hx
    simpa [collapse,n] using off x hx n i
  exact ⟨o,must_hit p big hy size (aff _ (fun _ _ => rfl)),must_hit q big hy size' (aff _ same)⟩

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
