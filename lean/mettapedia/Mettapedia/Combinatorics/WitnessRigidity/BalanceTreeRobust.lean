import Mettapedia.Combinatorics.WitnessRigidity.BalanceTreeDirections

/-!
# The sharp constant requires the full number of windows
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
open Finset JointTest FairCube
open scoped Classical

variable {I : Type*}

noncomputable section

variable {J : Type*} [Fintype I] [Fintype J] {w : Table I} {V : J → I × Vec I × Vec I}

theorem robust_count {C : ℝ} (h : Robust V C) :
    (Fintype.card I : ℝ) * (size I * size I) ≤ 4 * C * Fintype.card J := by
  have he := sum_le_sum (s := univ) (fun i _ => per_direction h i)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum] at he
  refine he.trans_eq ?_
  simp only [score,half_defect]
  rw [sum_comm]
  simp
  ring

abbrev All (I : Type*) := Σ i : I, Half i × Half i

def all : All I → I × Vec I × Vec I :=
  fun z => (z.1,z.2.1.val,z.2.2.val)

theorem all_count (I : Type*) [Fintype I] :
    4 * Fintype.card (All I) = Fintype.card I * (Fintype.card (Vec I) * Fintype.card (Vec I)) := by
  unfold All
  rw [Fintype.card_sigma,mul_sum]
  have he (i : I) : 4 * Fintype.card (Half i × Half i) =
      Fintype.card (Vec I) * Fintype.card (Vec I) := by
    rw [Fintype.card_prod,← half_count i]
    ring
  simp only [he,sum_const,card_univ,smul_eq_mul]

theorem needs_all (h : Robust V 1) : Fintype.card (All I) ≤ Fintype.card J := by
  have hh := robust_count h
  rw [mul_one] at hh
  have he : Fintype.card I * (Fintype.card (Vec I) * Fintype.card (Vec I)) ≤
      4 * Fintype.card J := by unfold size at hh;exact_mod_cast hh
  rw [← all_count] at he
  omega

theorem half_sum (i : I) (f : Vec I → ℝ) (h : ∀ x, f (FairCube.flip i x) = f x) :
    (∑ x, f x) = 2 * ∑ x : Half i, f x.val := by
  have hu := Fintype.sum_subtype_add_sum_subtype (fun y : Vec I => y i = false) f
  have hv := Equiv.sum_comp (other i) (fun x => f x.val)
  rw [← hu,← hv,two_mul]
  simp only [other,Equiv.coe_fn_mk,h]

omit [Fintype I] in
theorem flip_left (w : Table I) (i : I) (x y : Vec I) :
    defect w i (FairCube.flip i x) y = defect w i x y := by
  rw [identity,identity,twice,abs_sub_comm,add_comm]
  exact congrArg (· + _) (abs_sub_comm _ _)

omit [Fintype I] in
theorem flip_right (w : Table I) (i : I) (x y : Vec I) :
    defect w i x (FairCube.flip i y) = defect w i x y := by
  rw [identity,identity,twice,add_comm]

theorem all_score (w : Table I) : ∑ i, error w i = 4 * score all w := by
  simp only [score,Fintype.sum_sigma,Fintype.sum_prod_type,all]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  unfold error
  rw [half_sum i _ (by intro x; simp only [flip_left])]
  simp_rw [fun x => half_sum i (defect w i x) (flip_right w i x)]
  rw [← mul_sum]
  ring

theorem attained (I : Type*) [Fintype I] : Robust (all (I := I)) 1 := by
  intro w _ _ _
  refine ⟨balance w,is_fair w,?_⟩
  have he := stability w
  rw [all_score] at he
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
