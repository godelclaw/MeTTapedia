import Mettapedia.Combinatorics.WitnessRigidity.ServiceDualCell

/-!
# A uniform lower bound over all separated three-site masks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ServiceChoice
open Finset Service SpliceMasks Isolation
open scoped Classical BigOperators

noncomputable section


abbrev Word := Fin 3 → Symbol

def portion (M : Rule 3) (z : Word) (p : Bool) (i : Fin 3) :=
  feature p (M z i) (z i)

def lower (M : Rule 3) (z : Word) :=
  score (portion M z false 0) (portion M z false 1) (portion M z false 2)
    (portion M z true 0) (portion M z true 1) (portion M z true 2)

def load (M : Rule 3) := picked M (fun _ => W)

theorem lower_valid (M : Rule 3) (z : Word) :
    lower M z ≤ max (load M z - 999) 0 := by
  rw [load,picked,Fin.prod_univ_three]
  exact cell_bound _ _ _ _ _ _

theorem portion_mass {M : Rule 3} (h : Resolves M) (a b c : Bool) :
    (∑ z, portion M z a 0 * portion M z b 1 * portion M z c 2) = 8 := by
  have ht := h.common (w := fun i d => feature (![a,b,c] i) d)
    (t := fun _ => 2) (fun _ _ => feature_mass _ _)
  rw [Fin.prod_univ_three] at ht
  simp only [picked,Fin.prod_univ_three] at ht
  convert ht.trans (show (2 : ℚ) * 2 * 2 = 8 by norm_num) using 2
  all_goals first | rfl | (congr 1; exact Subsingleton.elim _ _)

theorem lower_mass {M : Rule 3} (h : Resolves M) : ∑ z, lower M z = 3348 := by
  simp only [lower,score,← mul_sum,sum_add_distrib,sum_sub_distrib,portion_mass h]
  norm_num

theorem three_lower {M : Rule 3} (h : admissible M) : 3348 ≤ bill W M 999 := by
  rw [← lower_mass ((admissible_iff M).mp h).resolves]
  exact sum_le_sum fun z _ => lower_valid M z

end

end Mettapedia.Combinatorics.WitnessRigidity.ServiceChoice
