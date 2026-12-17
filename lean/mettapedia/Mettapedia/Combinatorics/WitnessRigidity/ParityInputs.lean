import Mettapedia.Combinatorics.WitnessRigidity.ParityMasks

/-!
# Public affine readers on sign inputs

The input 0,1 becomes 1,−1 by an invertible affine map over
the ternary field. Every raw entry has its own output vector.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

variable {V B L : Type*} [AddCommGroup V] [Module F V] [Fintype B] [Fintype L]

def signedParity (x : L → Bool) := ∏ j, spin F (x j)

def reader (A : B → L → V) (z : V) (x : B → L → Bool) : V :=
  z + ∑ b, ∑ j, spin F (x b j) • A b j

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
