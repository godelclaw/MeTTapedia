import Mettapedia.Combinatorics.WitnessRigidity.GaussianSharpModel

/-!
# The eight rows satisfy one full-support equation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianSharp
open AddMonoidAlgebra GaussianTerm GaussianCover Matrix Finset
open scoped Classical

variable {r s t : R} {a b c : Col}

noncomputable def relation : Col → K :=
  ![1 + entry power,1 + entry (phase*power),1 - entry power,1 - entry (phase*power)]

theorem full_support (j : Col) : relation j ≠ 0 := by
  have n (t : Term) (d : t.deg = 1) : entry t ≠ 1 := by
    intro e
    have q : t = 1 := Term.injective (IsFractionRing.injective P K
      (show algebraMap P K t.pol = algebraMap P K (1 : Term).pol by
        rw [Term.pol_one,map_one]; exact e))
    rw [q,Term.deg_one] at d
    omega
  have a (t : Term) (d : t.deg = 1) : 1 + entry t ≠ 0 := by
    intro e
    apply n (-t) d
    change algebraMap P K (-t).pol = 1
    rw [Term.pol_neg,map_neg]
    exact (eq_neg_of_add_eq_zero_left e).symm
  have b (t : Term) (d : t.deg = 1) : 1 - entry t ≠ 0 := sub_ne_zero.mpr (n t d).symm
  fin_cases j
  · exact a power rfl
  · exact a (phase*power) rfl
  · exact b power rfl
  exact b (phase*power) rfl

theorem entry_neg (t : Term) : entry (-t) = -entry t := by
  change algebraMap P K (-t).pol = -algebraMap P K t.pol
  rw [Term.pol_neg,map_neg]

theorem law (r : R) : ∑ j, relation j * entry (data r j) = 0 := by
  rw [Fin.sum_univ_four]
  fin_cases r <;> simp [relation,data,rows,term,entry_neg] <;> ring

end Mettapedia.Combinatorics.WitnessRigidity.GaussianSharp
