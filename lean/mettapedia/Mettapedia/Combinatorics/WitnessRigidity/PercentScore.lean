import Mettapedia.Combinatorics.WitnessRigidity.PercentObservation
import Mettapedia.Combinatorics.WitnessRigidity.PercentArms

/-!
# Mean-zero single-site tests under the independent-set law
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I] {m : Bits I → ℝ} {i j : I} {x y : Bits I}
variable {U V : Bits I → Finset I} {T : I → Bits I → ℝ}

variable {G : I → I → Prop} {side : I → Bool} {t : Bool} {θ : ℝ} {S : Finset I}

def score (G : I → I → Prop) (side : I → Bool) (t : Bool) (i : I) (x : Bits I) : ℝ :=
  if side i = t ∧ Clear G x i then 179 * bit i x - Quiet i x else 0

def factor (G : I → I → Prop) (side : I → Bool) (t : Bool) (θ : ℝ) (i : I) (x : Bits I) :=
  1 + θ * score G side t i x

omit [Fintype I] in
theorem clear_eq (h : ∀ j, j ≠ i → x j = y j) (hn : ¬ G j i) :
    Clear G x j ↔ Clear G y j :=
  forall_congr' fun k => forall_congr' fun hk => by rw [h k (by rintro rfl; contradiction)]

theorem neutral_row (hs : Across G side) (hl : ∀ i j, G i j → G j i) (t : Bool) (θ : ℝ) :
    Row (source G) (factor G side t θ) where
  neutral i := by
    have hm := source_law hl (fun j hj => hs j j hj rfl)
    by_cases hi : side i = t
    · right
      constructor
      · intro j hj x y he
        by_cases ht : side j = t
        · have hh : ¬G j i := fun h => hs _ _ h (ht.trans hi.symm)
          simp only [factor,score,clear_eq he hh,bit,Quiet,he j hj]
        · simp [factor,score,ht]
      · intro f hf
        let g := fun x => if Clear G x i then f x else 0
        have hg : Ignores g i := by
          intro x y he
          simp only [g,clear_eq he (hm.loop i),hf x y he]
        have hh := hm.fixed (notMem_empty i) hg (by
          intro x _ hx
          by_contra hn
          simp [g,hn] at hx)
        have he (x) : source G x * (factor G side t θ i x * f x) =
            source G x * f x + θ * (179 * (source G x * (bit i x * g x)) -
              source G x * (Quiet i x * g x)) := by
          by_cases h : Clear G x i <;> simp [factor,score,hi,g,h]
          ring
        simp_rw [he]
        rw [sum_add_distrib,← mul_sum,sum_sub_distrib,← mul_sum,hh,sub_self,mul_zero,add_zero]
    · exact Or.inl (fun x => by simp [factor,score,hi])

omit [Fintype I] in
theorem score_bound (G : I → I → Prop) (side : I → Bool) (t : Bool) (i : I) (x : Bits I) :
    |score G side t i x| ≤ 179 := by
  unfold score
  split
  · cases hh : x i <;> norm_num [bit,Quiet,hh]
  · norm_num

omit [Fintype I] in
theorem score_sum (hx : Legal G x) (side : I → Bool) (t : Bool) (S : Finset I) :
    ∑ i ∈ S, score G side t i x = 179 * (onSide side t x S : ℝ) - idle G side t x S := by
  have he (i) : score G side t i x = 179 * (if x i = true ∧ side i = t then 1 else 0) -
      (if Live G x i ∧ side i = t then 1 else 0) := by
    cases hh : x i
    · by_cases hs : side i = t <;> simp [score,Live,hs,bit,Quiet,hh]
      split <;> norm_num
    · have hq : Clear G x i := fun _ hg => Bool.eq_false_iff.mpr (hx hg hh)
      by_cases hs : side i = t <;> simp [score,Live,hs,bit,Quiet,hh,hq]
  simp only [he,sum_sub_distrib,← mul_sum,← sum_filter,onSide,idle,sum_const,nsmul_eq_mul,mul_one]

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
