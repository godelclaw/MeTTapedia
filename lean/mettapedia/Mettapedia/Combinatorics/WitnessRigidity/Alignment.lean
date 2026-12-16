import Mettapedia.Combinatorics.WitnessRigidity.CellTests

/-!
# Synchronizing all active bits over any field

On a double, covariance multiplied by the cell mass is a product of
two bit differences and the two point masses. The difference of any
two active variances must vanish everywhere. Mixed covariances must
then be a single global sign times that common variance.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}

theorem Pivot.first_sum (p : Pivot f Y) (hy : y ⊆ Y) (i : ι) :
    ∑ x ∈ cell f Y y, f x * bit K i x = face f Y y * predict f Y i y := by
  rw [p.avg hy,mul_div_cancel₀ _ (p.face_ne hy)]

theorem Pivot.cov_sum (p : Pivot f Y) (hy : y ⊆ Y) (i j : ι) :
    cov f Y i j y = (∑ x ∈ cell f Y y, f x * (bit K i x * bit K j x)) -
      face f Y y * predict f Y i y * predict f Y j y := by
  have he : (fun x => residual f Y i x * bit K j x) =
      fun x => f x * ((bit K i x - predict f Y i x) * bit K j x) := by
    funext x; simp [residual,mul_assoc]
  have h (x) (hx : x ∈ cell f Y y) :
      f x * ((bit K i x - predict f Y i x) * bit K j x) =
        f x * (bit K i x * bit K j x) - predict f Y i y * (f x * bit K j x) := by
    rw [predict_eq (mem_cell.mp hx).2]
    ring
  rw [cov,he,face_mul,sum_congr rfl h,sum_sub_distrib,← mul_sum,p.first_sum hy]
  ring

theorem Pivot.double_product (p : Pivot f Y) (hy : y ⊆ Y) (hne : x ≠ z)
    (he : cell f Y y = {x,z}) (i j : ι) :
    face f Y y * cov f Y i j y =
      f x * f z * ((bit K i x - bit K i z) * (bit K j x - bit K j z)) := by
  rw [p.cov_sum hy,mul_sub,
    show face f Y y * (face f Y y * predict f Y i y * predict f Y j y) =
      (face f Y y * predict f Y i y) * (face f Y y * predict f Y j y) by ring,
    ← p.first_sum hy,← p.first_sum hy,face_eq_sum,he,sum_pair hne,sum_pair hne,sum_pair hne,
    sum_pair hne]
  ring

omit [DecidableEq K] [Fintype ι] in
theorem bit_difference (K : Type*) [Field K] (i : ι) (x z : Finset ι) :
    bit K i x - bit K i z = 0 ∨ bit K i x - bit K i z = 1 ∨
      bit K i x - bit K i z = -1 := by
  rcases bit_eq_zero_or_one K i x with e|e <;>
    rcases bit_eq_zero_or_one K i z with h|h <;> simp [e,h]

theorem Pivot.double_signs (p : Pivot f Y) (hy : y ⊆ Y) (hc : (cell f Y y).card = 2)
    (h : cov f Y i j y ≠ 0) :
    cov f Y i i y = cov f Y j j y ∧
      (cov f Y i j y = cov f Y i i y ∨ cov f Y i j y = -cov f Y i i y) := by
  obtain ⟨x,z,hne,he⟩ := card_eq_two.mp hc
  have e := p.double_product hy hne he
  have hn := mul_ne_zero (p.face_ne hy) h
  have hiff (u v : K) : u = v ↔ face f Y y * u = face f Y y * v :=
    (mul_right_inj' (p.face_ne hy)).symm
  rw [hiff,hiff (cov ..),hiff (cov f Y i j y) (-_),mul_neg,e,e,e]
  rw [e] at hn
  rcases bit_difference K i x z with ei|ei|ei <;>
    rcases bit_difference K j x z with ej|ej|ej <;>
    simp [ei,ej] at hn ⊢

theorem SmallPivot.mixed_pos (p : SmallPivot f Y) (hi : 0 < weight (residual f Y i))
    (hj : 0 < weight (residual f Y j)) : 0 < weight (cov f Y i j) := by
  obtain ⟨y,hy,hc,vi,vj⟩ := p.share (p.cov_test i i) (p.cov_test j j)
    (p.variance_pos hi) (p.variance_pos hj)
  apply weight_pos.mpr
  refine ⟨y,p.double_cov hy hc ?_ ?_⟩
  · rw [p.residual_full hy vi,hc]; decide
  · rw [p.residual_full hy vj,hc]; decide

theorem SmallPivot.variance_eq (p : SmallPivot f Y) (hi : 0 < weight (residual f Y i))
    (hj : 0 < weight (residual f Y j)) (y) : cov f Y i i y = cov f Y j j y := by
  by_contra hn
  obtain ⟨z,hz,hc,ha,hb⟩ := p.share (p.cov_test i j)
    ((p.cov_test i i).sub (p.cov_test j j)) (p.mixed_pos hi hj)
    (weight_pos.mpr ⟨y,sub_ne_zero.mpr hn⟩)
  exact hb (sub_eq_zero.mpr (p.double_signs hz hc ha).1)

theorem SmallPivot.cov_sign (p : SmallPivot f Y) (hi : 0 < weight (residual f Y i))
    (hj : 0 < weight (residual f Y j)) :
    (∀ y, cov f Y i j y = cov f Y i i y) ∨ ∀ y, cov f Y i j y = -cov f Y i i y := by
  by_contra! h
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  obtain ⟨z,hz,hc,ha,hb⟩ := p.share ((p.cov_test i j).sub (p.cov_test i i))
    ((p.cov_test i j).sub (p.cov_test i i).neg)
    (weight_pos.mpr ⟨u,sub_ne_zero.mpr hu⟩) (weight_pos.mpr ⟨v,sub_ne_zero.mpr hv⟩)
  have he : cov f Y i j z ≠ 0 := by
    by_cases h₀ : cov f Y i i z = 0
    · exact fun h => ha (sub_eq_zero.mpr (h.trans h₀.symm))
    have h₁ : cov f Y j j z ≠ 0 := (p.variance_eq hi hj z) ▸ h₀
    apply p.double_cov hz hc
    · rw [p.residual_full hz h₀,hc]; decide
    · rw [p.residual_full hz h₁,hc]; decide
  rcases (p.double_signs hz hc he).2 with e|e
  · exact ha (sub_eq_zero.mpr e)
  · exact hb (sub_eq_zero.mpr e)

end Mettapedia.Combinatorics.WitnessRigidity
