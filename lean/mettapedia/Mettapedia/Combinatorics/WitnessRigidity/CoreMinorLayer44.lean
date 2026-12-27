import Mettapedia.Combinatorics.WitnessRigidity.CoreMinorCertificate

/-!
# Doubled-row certificate on 8 letters with 4 private rows
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CoreMinor
open Finset Matrix SubsetTest ResidualKernel SquarePair
open scoped Classical

variable {K V A : Type*} [Field K] [Fintype V] [DecidableEq V]
  [CommRing A] [Algebra K A] {n t h r : ℕ}

namespace Layer44

def forms : Fin 4 → Row 8 :=
  ![![1,1,0,0,0,0,0,0],
    ![0,0,1,1,0,0,0,0],
    ![0,0,0,0,1,1,0,0],
    ![0,0,0,0,0,0,1,1]]

def left := indices 8 0 1 0
def right := indices 8 0 1 0

def target := table 1
  272

def dual := table 1
  257

set_option maxHeartbeats 3200000 in
theorem evaluate : cells forms left right target := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem check : inverse 1 4 dual target := by decide +kernel

theorem lower (odd : (2 : K) ≠ 0) :
    ∃ a : Fin 4 → Fin 8 → K, 1 ≤ (matrix 0 (twiceRows a)).rank :=
  ⟨_,verify forms left right dual target 4 (by decide)
    (by decide +kernel) (by decide +kernel) evaluate check odd⟩

end Layer44

end Mettapedia.Combinatorics.WitnessRigidity.CoreMinor
