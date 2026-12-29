import Mettapedia.Combinatorics.WitnessRigidity.ServiceGapResidual

/-!
# An exponential fractional gap against every separated joint choice
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ServiceGap
open Finset Service SpliceMasks ServiceChoice
open scoped Classical BigOperators

noncomputable section


variable {J : Type*} [Fintype J]

abbrev Joint (J : Type*) := (J × Fin 3 → Symbol) → J × Fin 3 → Bool

def value (M : Joint J) := ∑ y, tensor J service (M y) y

def row (M : Joint J) (y : J × Fin 3 → Symbol) (j : J) : Tile :=
  tile (sectionAt (M y) j) (sectionAt y j)

theorem product_bound {M : Joint J} (h : Separated M) :
    value M ≤ (3907/3) ^ Fintype.card J := by
  have he (x y) (hne : x ≠ y) : ∃ j, apart (row M x j) (row M y j) := by
    obtain ⟨⟨j,i⟩,hi,hc⟩ := h x y hne
    exact ⟨j,i,hc,hi⟩
  exact service_cover.power_bound (fun _ => Nat.cast_nonneg _) (row M) he

theorem product_attained (J : Type*) [Fintype J] :
    Separated (parallel J policy) ∧ value (parallel J policy) = 1293 ^ Fintype.card J := by
  refine ⟨(policy_sequential (fun _ => 0)).separated.parallel J,?_⟩
  unfold value
  rw [← policy_cost]
  convert parallel_mass J policy service using 2
  all_goals first | rfl | (congr 1; exact Subsingleton.elim _ _) | (congr 2; exact Subsingleton.elim _ _)

theorem exponential_gap (M : Joint J) (h : Separated M) :
    value M ≤ (3907/3921) ^ Fintype.card J * cost (tensor J witness) (tensor J service) := by
  rw [(fractional_optimum J).2.1,← mul_pow,show (3907/3921 : ℚ)*1307 = 3907/3 by norm_num]
  exact product_bound h

end

end Mettapedia.Combinatorics.WitnessRigidity.ServiceGap
