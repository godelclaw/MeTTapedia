import Mettapedia.Combinatorics.WitnessRigidity.BalanceTreePaired

/-!
# The cost of robustness in each direction, even with arbitrary fair output
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
open Finset JointTest FairCube
open scoped Classical

variable {I : Type*}

noncomputable section

variable {J : Type*} [Fintype I] [Fintype J] {w : Table I} {V : J → I × Vec I × Vec I}

def Robust (V : J → I × Vec I × Vec I) (C : ℝ) :=
  ∀ v, Positive v → total v = 1 → weights v = weights (flat I) →
    ∃ w, Fair w ∧ distance v w ≤ C * score V v

theorem flip_sum (f : Table I) (k : I) :
    (∑ x, ∑ y, f (FairCube.flip k x) (FairCube.flip k y)) = ∑ x, ∑ y, f x y := by
  calc
    _ = ∑ x, ∑ y, f (FairCube.flip k x) y :=
      sum_congr rfl fun x _ => Equiv.sum_comp (toggle k) (f (FairCube.flip k x))
    _ = _ := Equiv.sum_comp (toggle k) (fun x => ∑ y, f x y)

theorem direction {u : Table I} (hu : Fair u) (hw : Fair w) (t : ℝ) (k : I) :
    size I * size I * t ≤ 2 * distance (u + t • halfTable k) w := by
  let f : Table I := fun x y => |(u + t • halfTable k) x y - w x y|
  have he (x y : Vec I) : t ≤ f x y + f (FairCube.flip k x) (FairCube.flip k y) := by
    simp only [f,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← fair_iff.mp hu k x y,
      ← fair_iff.mp hw k x y,halfTable,flip_at]
    cases ha : x k <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,
      ite_false,mul_one,mul_zero,add_zero] <;> grind
  have hh := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => he x y
  simp only [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,flip_sum f k] at hh
  rw [two_mul,mul_assoc]
  exact hh

theorem per_direction {C : ℝ} (h : Robust V C) (k : I) :
    size I * size I ≤ 2 * C * score V (halfTable k) := by
  obtain ⟨t,ht,u,hu,hp,hw⟩ := perturb_along (halfTable k)
  obtain ⟨v,hv,he⟩ := h _ hp ((total_eq hw).trans (flat_total _)) hw
  rw [score_eq,cost_scale hu ht.le,← score_eq] at he
  apply le_of_mul_le_mul_right _ ht
  exact (direction hu hv t k).trans (by nlinarith)

end

end Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
