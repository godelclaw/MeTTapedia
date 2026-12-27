import Mettapedia.Combinatorics.WitnessRigidity.CoreMinorSmall
import Mettapedia.Combinatorics.WitnessRigidity.CoreMinorLayer41
import Mettapedia.Combinatorics.WitnessRigidity.CoreMinorLayer42
import Mettapedia.Combinatorics.WitnessRigidity.CoreMinorLayer43
import Mettapedia.Combinatorics.WitnessRigidity.CoreMinorLayer44

/-!
# Three certified rank profiles in every characteristic except two
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CoreMinor
open Finset Matrix SubsetTest ResidualKernel SquarePair
open scoped Classical

variable {K V A : Type*} [Field K] [Fintype V] [DecidableEq V]
  [CommRing A] [Algebra K A] {n t h r : ℕ}

def four : ℕ → ℕ
  | 0 => 6
  | 1 => 3
  | 2 => 1
  | _ => 0

theorem four_profile (odd : (2 : K) ≠ 0) : Profile K (Fin 4) 2 four := by
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · refine ⟨0,?_⟩
    rw [Nat.sub_zero,SquarePair.empty (by simp)]
    decide
  · exact Layer21.lower odd
  · exact Layer22.lower odd


def six : ℕ → ℕ
  | 0 => 20
  | 1 => 9
  | 2 => 4
  | 3 => 1
  | _ => 0

theorem six_profile (odd : (2 : K) ≠ 0) : Profile K (Fin 6) 3 six := by
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · refine ⟨0,?_⟩
    rw [Nat.sub_zero,SquarePair.empty (by simp)]
    decide
  · exact Layer31.lower odd
  · exact Layer32.lower odd
  · exact Layer33.lower odd


def eight : ℕ → ℕ
  | 0 => 70
  | 1 => 29
  | 2 => 13
  | 3 => 5
  | 4 => 1
  | _ => 0

theorem eight_profile (odd : (2 : K) ≠ 0) : Profile K (Fin 8) 4 eight := by
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · refine ⟨0,?_⟩
    rw [Nat.sub_zero,SquarePair.empty (by simp)]
    decide
  · exact Layer41.lower odd
  · exact Layer42.lower odd
  · exact Layer43.lower odd
  · exact Layer44.lower odd

end Mettapedia.Combinatorics.WitnessRigidity.CoreMinor
