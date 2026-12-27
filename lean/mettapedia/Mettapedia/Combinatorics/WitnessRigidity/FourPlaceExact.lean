import Mettapedia.Combinatorics.WitnessRigidity.FourPlaceLower

/-!
# Three explicit masks and the exact minimum
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FourPlace
open Finset Equiv EdgeRank PlaceArc
open scoped Classical

variable {K : Type*} [Field K]

/-- Cycle the first three rows of the four-letter identity. -/
def base : Letter → Letter → ℤ :=
  ![![1,-1,-1,1],![1,1,0,0],![0,0,1,1],![-1,1,-1,1]]

def mask (k : Fin 3) (i : Letter) :=
  if i.val < 3 then base ⟨(i.val+k.val)%3,by omega⟩ else base i

theorem signs : ∀ i, parity (perm i) =
    ∑ k : Fin 3, ∏ j : Letter, mask k j (perm i j) := by
  decide +kernel

theorem three : Expansion (signValue K (Y := Letter))
    (fun k i j => (mask k i j : K)) (fun _ => 1) := by
  intro p
  obtain ⟨i,rfl⟩ := onto p
  simpa only [parity,signValue,product,Int.cast_sum,Int.cast_prod,one_mul] using
    congrArg (Int.cast (R := K)) (signs i)

theorem permanent :
    Formula (fun k => Matrix.of (fun i j => (mask k j i : K))) (fun _ => 1) :=
  (formula_iff _ _).mpr three

theorem fewer {n : ℕ} (h : n < 3) (u : Border (Fin n) (signValue K (Y := Letter))) :
    Border (Fin 2) (signValue K (Y := Letter)) := by
  intro q van
  apply u q
  intro y a c e
  have cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases cases with rfl|rfl|rfl
  · apply van y 0 0
    intro p
    simpa using e p
  · apply van y ![a 0,0] ![c 0,0]
    intro p
    simpa [Fin.sum_univ_two] using e p
  exact van _ _ _ e

theorem exact_border (odd : (2 : K) ≠ 0) :
    IsLeast {n : ℕ | Border (Fin n) (signValue K (Y := Letter))} 3 :=
  ⟨three.border,fun _ h => Nat.le_of_not_gt (fun small => excluded odd (fewer small h))⟩

end Mettapedia.Combinatorics.WitnessRigidity.FourPlace
