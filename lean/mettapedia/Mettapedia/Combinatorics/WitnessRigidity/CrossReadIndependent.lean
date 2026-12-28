import Mettapedia.Combinatorics.WitnessRigidity.CrossReadCylinder

/-!
# Exact overlap prices for adaptive readers under independent bits
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CrossRead
open Finset CrossMass
open scoped Classical

variable {I A B : Type*}

noncomputable section

variable {x : Bits I} {i : I} [Fintype I] {C : ℝ} {t : I → ℝ}
variable {m : Bits I → ℝ} {S T : Finset I}

def matchProb (t : I → ℝ) (x : Bits I) (i : I) := if x i then t i else 1 - t i

theorem Fresh.next (hf : Fresh m i (t i)) (hi : i ∉ S) (x : Bits I) :
    cyl m x (insert i S) = matchProb t x i * cyl m x S := by
  let f (y : Bits I) : ℝ := if Agrees x y S then 1 else 0
  have ha : Ignores f i := by
    intro y z he
    have hh : Agrees x y S ↔ Agrees x z S := by
      unfold Agrees
      exact forall_congr' fun j => forall_congr' fun hj => by
        rw [he j (fun h => hi (h ▸ hj))]
    simp only [f,hh]
  have hg (y : Bits I) : Agrees x y (insert i S) ↔ y i = x i ∧ Agrees x y S := by
    simp [Agrees]
  have hd : cyl m x S = ∑ y, m y * f y := by simp [cyl,f,mul_ite]
  rw [hd]
  cases hx : x i
  · rw [matchProb,hx,ite_eq_right Bool.false_ne_true,sub_mul,one_mul,← hf f ha,← sum_sub_distrib]
    apply sum_congr rfl
    intro y _
    cases hy : y i <;> by_cases he : Agrees x y S <;> simp [hg,hx,bit,f,he,hy]
  · rw [matchProb,hx,ite_eq_left rfl,← hf f ha]
    apply sum_congr rfl
    intro y _
    cases hy : y i <;> simp [hg,hx,bit,f,hy,mul_ite]

def Independent (m : Bits I → ℝ) (t : I → ℝ) :=
  ∀ i, Fresh m i (t i)

theorem Independent.cylinder (hi : Independent m t) (hm : Distribution m)
    (x : Bits I) (S : Finset I) : cyl m x S = ∏ i ∈ S, matchProb t x i := by
  induction S using Finset.induction_on with
  | empty => simp [cyl,Agrees,hm.total]
  | @insert i S h ih => rw [(hi i).next h,prod_insert h,ih]

theorem Independent.product (hi : Independent m t) (hm : Distribution m)
    (x : Bits I) (S T : Finset I) :
    cyl m x (S ∪ T) * cyl m x (S ∩ T) = cyl m x S * cyl m x T := by
  simp_rw [hi.cylinder hm]
  exact prod_union_inter

theorem Independent.ratio (hi : Independent m t) (hm : Distribution m)
    (hC : 1 ≤ C * ∏ i ∈ S ∩ T, matchProb t x i) : Ratio m x S T C := by
  rw [Ratio,← hi.product hm,mul_left_comm,hi.cylinder hm x (S ∩ T)]
  exact le_mul_of_one_le_right (cyl_pos hm _ _) hC

end

end Mettapedia.Combinatorics.WitnessRigidity.CrossRead
