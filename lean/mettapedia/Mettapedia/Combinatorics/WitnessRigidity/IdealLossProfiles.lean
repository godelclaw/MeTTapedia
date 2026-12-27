import Mettapedia.Combinatorics.WitnessRigidity.IdealLossLarge
import Mettapedia.Combinatorics.WitnessRigidity.IdealLossSmall

/-!
# Rank and nullity bounds fill every core layer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IdealLoss
open Finset Matrix SubsetTest ResidualKernel SquarePair
open scoped Classical

variable {K V Y D R : Type*} [Field K] [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [CommRing R] {h t p r : ℕ} {q : ℕ → ℕ} {n k : ℕ}

def Matches (t : ℕ) (f g : ℕ → ℕ) :=
  ∀ i ≤ t, f i + g i = (2*t).choose (t-i)

omit [Fintype V] in
theorem vacuous :
    ∃ (v : Choice V t h p 0) (z : Fin h → V → K), IsUnit (minor v z) := by
  let v : Choice V t h p 0 := ⟨Fin.elim0,Fin.elim0,Fin.elim0,fun j => Fin.elim0 j⟩
  exact ⟨v,0,by rw [show minor v (0 : Fin h → V → K) = 1 from Subsingleton.elim _ _]
                exact isUnit_one⟩

def fourLoss : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | _ => 0

theorem four_loss (odd : (2 : K) ≠ 0) : Certified K (Fin 4) 2 3 fourLoss := by
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · exact vacuous
  · exact Witness21.upper odd
  · exact vacuous

theorem four_match : Matches 2 CoreMinor.four fourLoss := by
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> decide


def sixLoss : ℕ → ℕ
  | 0 => 0
  | 1 => 6
  | 2 => 2
  | _ => 0

theorem six_loss (odd : (2 : K) ≠ 0) : Certified K (Fin 6) 3 3 sixLoss := by
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact vacuous
  · exact Witness31.upper odd
  · exact Witness32.upper odd
  · exact vacuous

theorem six_match : Matches 3 CoreMinor.six sixLoss := by
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> decide


def eightLoss : ℕ → ℕ
  | 0 => 0
  | 1 => 27
  | 2 => 15
  | 3 => 3
  | _ => 0

theorem eight_loss (odd : (2 : K) ≠ 0) : Certified K (Fin 8) 4 3 eightLoss := by
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact vacuous
  · exact Witness41.upper odd
  · exact Witness42.upper odd
  · exact Witness43.upper odd
  · exact vacuous

theorem eight_match : Matches 4 CoreMinor.eight eightLoss := by
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> decide

end Mettapedia.Combinatorics.WitnessRigidity.IdealLoss
