import Mettapedia.Combinatorics.WitnessRigidity.CoreMinorCertificate

/-!
# Doubled-row certificate on 8 letters with 3 private rows
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CoreMinor
open Finset Matrix SubsetTest ResidualKernel SquarePair
open scoped Classical

variable {K V A : Type*} [Field K] [Fintype V] [DecidableEq V]
  [CommRing A] [Algebra K A] {n t h r : ℕ}

namespace Layer43

def forms : Fin 3 → Row 8 :=
  ![![0,1,0,-1,-1,0,0,1],
    ![-1,-1,1,0,0,1,1,-1],
    ![1,1,0,1,0,0,1,0]]

def left := indices 8 1 5 18056
def right := indices 8 1 5 9985

def target := table 5
  28699348029522117220964627244026414777635517609525604941543803846904

def dual := table 5
  27224151583816225895751313816068477752016327126342431200894417762550

set_option maxHeartbeats 3200000 in
theorem evaluate : cells forms left right target := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem check : inverse 5 7 dual target := by decide +kernel

theorem lower (odd : (2 : K) ≠ 0) :
    ∃ a : Fin 3 → Fin 8 → K, 5 ≤ (matrix 1 (twiceRows a)).rank :=
  ⟨_,verify forms left right dual target 7 (by decide)
    (by decide +kernel) (by decide +kernel) evaluate check odd⟩

end Layer43

end Mettapedia.Combinatorics.WitnessRigidity.CoreMinor
