import Mettapedia.Combinatorics.WitnessRigidity.CoreMinorCertificate

/-!
# All nonempty layers on four and six letters
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CoreMinor
open Finset Matrix SubsetTest ResidualKernel SquarePair
open scoped Classical

variable {K V A : Type*} [Field K] [Fintype V] [DecidableEq V]
  [CommRing A] [Algebra K A] {n t h r : ℕ}

namespace Layer21

def forms : Fin 1 → Row 4 :=
  ![![1,1,1,1]]

def left := indices 4 1 3 36
def right := indices 4 1 3 33

def target := table 3
  1211310106410285204635906

def dual := table 3
  1206578498505726969118465

set_option maxHeartbeats 3200000 in
theorem evaluate : cells forms left right target := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem check : inverse 3 2 dual target := by decide +kernel

theorem lower (odd : (2 : K) ≠ 0) :
    ∃ a : Fin 1 → Fin 4 → K, 3 ≤ (matrix 1 (twiceRows a)).rank :=
  ⟨_,verify forms left right dual target 2 (by decide)
    (by decide +kernel) (by decide +kernel) evaluate check odd⟩

end Layer21


namespace Layer22

def forms : Fin 2 → Row 4 :=
  ![![1,1,0,0],
    ![0,0,1,1]]

def left := indices 4 0 1 0
def right := indices 4 0 1 0

def target := table 1
  260

def dual := table 1
  257

set_option maxHeartbeats 3200000 in
theorem evaluate : cells forms left right target := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem check : inverse 1 2 dual target := by decide +kernel

theorem lower (odd : (2 : K) ≠ 0) :
    ∃ a : Fin 2 → Fin 4 → K, 1 ≤ (matrix 0 (twiceRows a)).rank :=
  ⟨_,verify forms left right dual target 2 (by decide)
    (by decide +kernel) (by decide +kernel) evaluate check odd⟩

end Layer22


namespace Layer31

def forms : Fin 1 → Row 6 :=
  ![![1,1,1,1,1,1]]

def left := indices 6 2 9 74971732270038
def right := indices 6 2 9 73872042365648

def target := table 9
  1414791747922495615555569411976360129537226315952927783972305690599911724268046736354832478301161946118889486283111905372223371364815242640956018782530553478733721759625686775703544235560987636398740579601964231471268098

def dual := table 9
  1420275060911009012117219260786216825624355456930145318932246465605319977730246715211987271808938307796214274421745969532290501509344262396280475066422618446632355514175588361004615197781678419208530443638774493400137986

set_option maxHeartbeats 3200000 in
theorem evaluate : cells forms left right target := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem check : inverse 9 3 dual target := by decide +kernel

theorem lower (odd : (2 : K) ≠ 0) :
    ∃ a : Fin 1 → Fin 6 → K, 9 ≤ (matrix 2 (twiceRows a)).rank :=
  ⟨_,verify forms left right dual target 3 (by decide)
    (by decide +kernel) (by decide +kernel) evaluate check odd⟩

end Layer31


namespace Layer32

def forms : Fin 2 → Row 6 :=
  ![![1,1,1,0,0,1],
    ![0,1,1,1,1,0]]

def left := indices 6 1 4 726
def right := indices 6 1 4 721

def target := table 4
  11172534902178969544859104409397783621140740

def dual := table 4
  11128722383063424229787067711861738726096129

set_option maxHeartbeats 3200000 in
theorem evaluate : cells forms left right target := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem check : inverse 4 3 dual target := by decide +kernel

theorem lower (odd : (2 : K) ≠ 0) :
    ∃ a : Fin 2 → Fin 6 → K, 4 ≤ (matrix 1 (twiceRows a)).rank :=
  ⟨_,verify forms left right dual target 3 (by decide)
    (by decide +kernel) (by decide +kernel) evaluate check odd⟩

end Layer32


namespace Layer33

def forms : Fin 3 → Row 6 :=
  ![![1,1,0,0,0,0],
    ![0,0,1,1,0,0],
    ![0,0,0,0,1,1]]

def left := indices 6 0 1 0
def right := indices 6 0 1 0

def target := table 1
  264

def dual := table 1
  257

set_option maxHeartbeats 3200000 in
theorem evaluate : cells forms left right target := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem check : inverse 1 3 dual target := by decide +kernel

theorem lower (odd : (2 : K) ≠ 0) :
    ∃ a : Fin 3 → Fin 6 → K, 1 ≤ (matrix 0 (twiceRows a)).rank :=
  ⟨_,verify forms left right dual target 3 (by decide)
    (by decide +kernel) (by decide +kernel) evaluate check odd⟩

end Layer33

end Mettapedia.Combinatorics.WitnessRigidity.CoreMinor
