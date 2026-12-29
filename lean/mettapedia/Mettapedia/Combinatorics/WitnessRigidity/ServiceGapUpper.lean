import Mettapedia.Combinatorics.WitnessRigidity.ServiceGapTable

/-!
# A constant upper total of 1307 over every separated mask
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ServiceGap
open Finset Service SpliceMasks ServiceChoice
open scoped Classical BigOperators

noncomputable section


theorem line_eq {f : Entry → ℕ} (h : marginals f) (c d : Bool) :
    (f (c,0) : ℚ) + f (c,1) + f (c,2) = (f (d,0) : ℚ) + f (d,1) + f (d,2) := by
  unfold marginals at h
  cases c <;> cases d
  · rfl
  · exact_mod_cast h
  · exact_mod_cast h.symm
  rfl

theorem upper_signal : NoSignal upper := by
  intro i c x a
  fin_cases i <;>
    simp [Fin.sum_univ_three,upper,scoreAt,onTile,tile,Function.update,
      show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide]
  · exact line_eq (table_lines _ _).1 _ _
  · exact line_eq (table_lines _ _).2.1 _ _
  exact line_eq (table_lines _ _).2.2 _ _

def fold (f : Word → ℕ) :=
  let step (g : Symbol → ℕ) := g 0 + g 1 + g 2
  step fun x => step fun y => step fun z => f ![x,y,z]

theorem fold_eq (f : Word → ℕ) : ∑ x, (f x : ℚ) = (fold f : ℚ) := by
  rw [← Equiv.sum_comp triple (fun x => (f x : ℚ))]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_three,fold,Nat.cast_add]
  rfl

theorem upper_mass : ∑ x, upper (fun _ => false) x = 1307 := by
  unfold upper scoreAt
  rw [fold_eq]
  exact_mod_cast (show fold (fun x => onTile allowance (tile (fun _ => false) x)) = 1307 by decide)

theorem upper_total {M : Rule 3} (h : Separated M) : ∑ x, upper (M x) x = 1307 := by
  have he := upper_signal.total h (fun _ => false)
  rw [← upper_mass]
  convert he using 2
  all_goals first | rfl | (congr 1; exact Subsingleton.elim _ _)

end

end Mettapedia.Combinatorics.WitnessRigidity.ServiceGap
