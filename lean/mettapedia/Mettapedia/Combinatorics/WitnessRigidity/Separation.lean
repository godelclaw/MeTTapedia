import Mettapedia.Combinatorics.WitnessRigidity.Direction

/-!
# A lossless projection by one extra bit

A single coordinate with nonzero residual separates the hits in
every cell. Each original coordinate is affine on these projected
points. The conclusion includes exact recovery of the signed weights.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}

omit [DecidableEq K] in
theorem predict_restrict {S : Finset ι} (hs : Y ⊆ S) (f : Finset ι → K) (j : ι) (x : Finset ι) :
    predict f Y j (x ∩ S) = predict f Y j x := by
  simp only [predict,inter_assoc,inter_eq_right.mpr hs]

theorem inactive_prediction (h : ¬ 0 < weight (residual f Y j)) (hx : f x ≠ 0) :
    bit K j x = predict f Y j x := by
  by_contra hn
  exact h (weight_pos.mpr ⟨x,mul_ne_zero hx (sub_ne_zero.mpr hn)⟩)

theorem Pivot.active_outside (p : Pivot f Y) (hi : 0 < weight (residual f Y i)) :
    i ∉ Y := by
  intro hiY
  obtain ⟨x,hx⟩ := weight_pos.mp hi
  apply hx
  have he : predict f Y i (x ∩ Y) = bit K i x := by
    apply p.predict_of_constant inter_subset_right
    intro z hz
    have e := congrArg (fun t => i ∈ t) (mem_cell.mp hz).2
    simp only [mem_inter,hiY,and_true] at e
    simp [bit,e]
  rw [predict_restrict (Subset.refl _) f i] at he
  rw [residual,he,sub_self,mul_zero]

/-- Every physical coordinate is affine in the observed bits plus one
extra bit, wherever the table is nonzero. -/
theorem SmallPivot.recover (p : SmallPivot f Y) (hi : 0 < weight (residual f Y i)) (j : ι) :
    ∃ L : Finset ι → K, LinearForm L ∧ ∀ x, f x ≠ 0 → L (x ∩ insert i Y) = bit K j x := by
  have hs : Y ⊆ insert i Y := subset_insert ..
  by_cases hj : 0 < weight (residual f Y j)
  · obtain ⟨b,hb⟩ := p.direction hj hi
    have hl := ((LinearForm.bit K i).orient b).sub ((p.predict_linear i).orient b)
    refine ⟨_,(p.predict_linear j).sub ((LinearForm.const 0).sub hl),?_⟩
    intro x hx
    have he : bit K i (x ∩ insert i Y) = bit K i x := by simp [bit]
    rw [predict_restrict hs,predict_restrict hs,he]
    linear_combination -(hb x hx)
  · exact ⟨_,p.predict_linear j,fun x hx =>
      (predict_restrict hs f j x).trans (inactive_prediction hj hx).symm⟩

theorem SmallPivot.injective (p : SmallPivot f Y) (hi : 0 < weight (residual f Y i)) :
    Set.InjOn (fun x => x ∩ insert i Y) {x | f x ≠ 0} := by
  intro x hx z hz e
  apply ext_bit (K := K)
  intro j
  obtain ⟨L,_,h⟩ := p.recover hi j
  exact (h x hx).symm.trans ((congrArg L e).trans (h z hz))

theorem SmallPivot.separates (p : SmallPivot f Y) (hi : 0 < weight (residual f Y i))
    (hx : x ∈ cell f Y y) (hz : z ∈ cell f Y y) (he : bit K i x = bit K i z) : x = z := by
  apply p.injective hi (mem_cell.mp hx).1 (mem_cell.mp hz).1
  dsimp only
  by_cases a : i ∈ x <;> by_cases b : i ∈ z
  · rw [inter_insert_of_mem a,inter_insert_of_mem b,(mem_cell.mp hx).2,(mem_cell.mp hz).2]
  · simp [bit,a,b] at he
  · simp [bit,a,b] at he
  · rw [inter_insert_of_notMem a,inter_insert_of_notMem b,(mem_cell.mp hx).2,(mem_cell.mp hz).2]

theorem SmallPivot.size (p : SmallPivot f Y) (y : Finset ι) :
    (cell f Y y).card ≤ 2 := by
  rcases le_or_gt (cell f Y y).card 1 with h|h
  · omega
  obtain ⟨i,hi⟩ := exists_active h
  have hb : (cell f Y y).card ≤ ({0,1} : Finset K).card := by
    apply card_le_card_of_injOn (bit K i)
    · intro x _
      simpa only [Finset.mem_coe,mem_insert,mem_singleton] using bit_eq_zero_or_one K i x
    · exact fun _ hx _ hz he => p.separates (active_pos hi) hx hz he
  simpa using hb

theorem SmallPivot.cell_size (p : SmallPivot f Y) (hi : 0 < weight (residual f Y i))
    (hy : y ⊆ Y) :
    (cell f Y y).card = 1 + (if cov f Y i i y ≠ 0 then 1 else 0 : ℕ) := by
  have := card_pos.mpr (p.nonempty hy)
  have := p.size y
  by_cases hs : (cell f Y y).card ≤ 1
  · rw [(p.cov_test i i).single _ hy hs]; simp; omega
  have hc : (cell f Y y).card = 2 := by omega
  obtain ⟨j,hj⟩ := exists_active (not_le.mp hs)
  have hv := p.double_cov hy hc hj hj
  rw [p.variance_eq hi (active_pos hj) y,ite_eq_left hv,hc]

theorem SmallPivot.count (p : SmallPivot f Y) (hi : 0 < weight (residual f Y i)) :
    weight f = 2^Y.card + weight (cov f Y i i) := by
  rw [← sum_cell_card f Y,sum_congr rfl (fun y hy => p.cell_size hi (mem_powerset.mp hy)),
    sum_add_distrib,sum_const_nat (m := 1) (fun _ _ => rfl),card_powerset,mul_one,
    sum_presence _ _ (p.cov_test i i).outside]

end Mettapedia.Combinatorics.WitnessRigidity
