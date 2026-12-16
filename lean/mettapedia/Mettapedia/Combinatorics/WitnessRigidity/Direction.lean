import Mettapedia.Combinatorics.WitnessRigidity.Joint
import Mettapedia.Combinatorics.WitnessRigidity.Transport

/-!
# A single residual direction over every field

The quadratic alignment chooses an orientation for each bit. A cubic
test certifies that the oriented means are compatible cell by cell.
One match in each cell then suffices for global equality of residuals.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}

/-- Choose whether to complement a bit, also acting on affine means. -/
def orient (b : Bool) (t : K) : K := if b then 1-t else t

omit [DecidableEq ι] [Fintype ι] [DecidableEq K] in
theorem LinearForm.orient (hg : LinearForm g) (b : Bool) :
    LinearForm (fun x => WitnessRigidity.orient b (g x)) := by
  classical
  cases b
  · exact hg
  · exact (LinearForm.const _).sub hg

theorem Pivot.joint (p : Pivot f Y) (hy : y ⊆ Y) (b : Bool)
    (hv : cov f Y i i y = cov f Y j j y)
    (hc : cov f Y i j y = if b then -cov f Y i i y else cov f Y i i y) :
    Joint (cell f Y y) f (bit K i) (fun x => orient b (bit K j x))
      (predict f Y i y) (orient b (predict f Y j y)) := by
  have v := p.cov_diagonal hy i
  have w := p.cov_diagonal hy j
  have m := p.cov_sum hy i j
  constructor
  · rw [← face_eq_sum]
    exact p.face_ne hy
  · exact fun x _ => bit_eq_zero_or_one K i x
  · intro x _
    rcases bit_eq_zero_or_one K j x with h|h <;> cases b <;> simp [orient,h]
  · rw [← face_eq_sum,p.first_sum hy]
  · cases b
    · exact (p.first_sum hy j).trans (by rw [← face_eq_sum]; rfl)
    · simp only [orient,ite_true,mul_sub,mul_one,sum_sub_distrib]
      rw [← face_eq_sum,p.first_sum hy]
  · cases b
    · simp only [Bool.false_eq_true,ite_false,orient] at hc ⊢
      rw [← face_eq_sum]
      linear_combination -m + hc + v
    · simp only [orient,ite_true] at hc ⊢
      simp only [mul_sub,mul_one,sum_sub_distrib]
      rw [← face_eq_sum,p.first_sum hy]
      linear_combination m - hc + v
  · apply mul_left_cancel₀ (p.face_ne hy)
    cases b <;> simp only [orient,ite_true,Bool.false_eq_true,ite_false] <;>
      linear_combination hv - v + w

theorem SmallPivot.direction (p : SmallPivot f Y) (hi : 0 < weight (residual f Y i))
    (hj : 0 < weight (residual f Y j)) :
    ∃ b, ∀ x, f x ≠ 0 →
      bit K i x - predict f Y i x = orient b (bit K j x) - orient b (predict f Y j x) := by
  obtain ⟨b,hb⟩ : ∃ b : Bool, ∀ y, cov f Y i j y =
      if b then -cov f Y i i y else cov f Y i i y := by
    rcases p.cov_sign hi hj with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have q (y) (hy : y ⊆ Y) := p.joint hy b (p.variance_eq hi hj y) (hb y)
  have lh := (p.predict_linear j).orient b
  have ld := (p.predict_linear i).sub lh
  have h (y) (hy : y ⊆ Y) :
      ∃ x ∈ cell f Y y, bit K i x - predict f Y i x -
        (orient b (bit K j x) - orient b (predict f Y j x)) = 0 := by
    have hc : predict f Y i y ≠ 0 → predict f Y i y ≠ 1 → (2:K) ≠ 0 →
        predict f Y i y = orient b (predict f Y j y) := by
      intro h₀ h₁ ht
      apply sub_eq_zero.mp
      apply p.refinement (p.cov_test i i) ld _ y ((p.cov_ne_iff hy _).mpr ⟨h₀,h₁⟩)
      intro z hz hv hne
      obtain ⟨hg,hg'⟩ := (p.cov_ne_iff hz i).mp hv
      exact (q z hz).four ht hg hg' (sub_ne_zero.mp hne)
    obtain ⟨x,hx,he⟩ := (q y hy).match_of_means hc
    exact ⟨x,hx,by rw [predict_eq (mem_cell.mp hx).2,predict_eq (mem_cell.mp hx).2,he,
      sub_self]⟩
  have ha := ((LinearForm.bit K i).sub (p.predict_linear i)).sub
    (((LinearForm.bit K j).orient b).sub lh)
  exact ⟨b,fun x hx => sub_eq_zero.mp (p.extend ha h x hx)⟩

/-- All the nonzero residual tables are equal up to a global sign. -/
theorem SmallPivot.residual_sign (p : SmallPivot f Y) (hi : 0 < weight (residual f Y i))
    (hj : 0 < weight (residual f Y j)) :
    residual f Y i = residual f Y j ∨ residual f Y i = fun x => -residual f Y j x := by
  obtain ⟨b,hb⟩ := p.direction hi hj
  cases b
  · left
    funext x
    by_cases h : f x = 0
    · simp [residual,h]
    · exact congrArg (fun t => f x * t) (hb x h)
  · right
    funext x
    by_cases h : f x = 0
    · simp [residual,h]
    · rw [residual,residual,hb x h]
      simp only [orient,ite_true]
      ring

end Mettapedia.Combinatorics.WitnessRigidity
