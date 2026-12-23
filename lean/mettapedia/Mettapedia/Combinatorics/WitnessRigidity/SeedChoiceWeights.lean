import Mettapedia.Combinatorics.WitnessRigidity.SeedChoiceFull
import Mettapedia.Combinatorics.WitnessRigidity.CompletionMomentLeading

/-!
# Turning an alternating sum into two actual observation laws
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
open JointTest ObservationLaw CompletionMoment
variable {I W O : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {f : (I → Bool) → Bool} {v : (I → Bool) → ℤ}
def magnitude (v : (I → Bool) → ℤ) := ∑ x, |(v x : ℝ)|

def side (v : (I → Bool) → ℤ) (d : ℝ) (x : I → Bool) :=
  (|(v x : ℝ)| + d * v x) / magnitude v

omit [Nonempty I] in
theorem magnitude_pos (h : test v f ≠ 0) : 0 < magnitude v := by
  obtain ⟨x,hx,he⟩ := exists_ne_zero_of_sum_ne_zero h
  have hn : v x ≠ 0 := by intro hh; simp [hh] at he
  exact (show 0 < |(v x : ℝ)| from abs_pos.mpr (by exact_mod_cast hn)).trans_le
    (single_le_sum (f := fun x => |(v x : ℝ)|) (fun _ _ => abs_nonneg _) hx)

theorem side_law (hv : Alternating v) (ht : test v f ≠ 0)
    {d : ℝ} (hd : |d| = 1) : Law (side v d) := by
  constructor
  · intro i
    apply div_nonneg _ (magnitude_pos ht).le
    have hh := neg_abs_le (d * v i)
    rw [abs_mul,hd,one_mul] at hh
    exact neg_le_iff_add_nonneg'.mp hh
  have hh : ∑ x, (v x : ℝ) = 0 := by exact_mod_cast zero hv
  unfold side
  simp only [div_eq_mul_inv]
  rw [← sum_mul,sum_add_distrib,← mul_sum,hh,mul_zero,add_zero,← magnitude,
    mul_inv_cancel₀ (magnitude_pos ht).ne']

omit [Nonempty I] in
theorem deleted (hv : Alternating v) :
    Deletions (side v 1) (side v (-1)) (fun x => x) (fun x => x) := by
  intro i y
  let e : Equiv.Perm (I → Bool) := (show Function.Involutive (ParityFace.flip i)
    from twice i).toPerm
  apply Fintype.sum_equiv e
  intro x
  have he : omitAt i (e x) = omitAt i x := funext fun j => flip_away j.property x
  have hh : v (e x) = -v x := hv i x
  simp [Function.comp_apply,he,side,hh]

omit [Nonempty I] in
theorem disparity (v : (I → Bool) → ℤ) (f : (I → Bool) → Bool) :
    contrast (side v 1) (side v (-1)) id id (JointTest.bit (fun x => f x = true)) =
      (2 * test v f : ℝ) / magnitude v := by
  rw [contrast,mean,mean,← sum_sub_distrib,test,Int.cast_sum,mul_sum,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  cases hx : f x <;> simp [JointTest.bit,hx,side]
  ring

theorem separate (hv : Alternating v) (ht : test v f ≠ 0) (b : Bool) :
    contrast (side v 1) (side v (-1)) id id (JointTest.bit (fun x => f x = b)) ≠ 0 := by
  have he : contrast (side v 1) (side v (-1)) id id
      (JointTest.bit (fun x => f x = true)) ≠ 0 := by
    rw [disparity]
    exact div_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast ht)) (magnitude_pos ht).ne'
  cases b
  · have hh : JointTest.bit (fun x => f x = false) =
        fun x => 1 * (1 - JointTest.bit (fun y => f y = true) x) := by
      ext x
      cases hx : f x <;> simp [JointTest.bit,hx]
    rw [hh,complement (side_law hv ht (by simp)) (side_law hv ht (by simp))]
    exact mul_ne_zero (by norm_num) he
  exact he

end Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
