import Mettapedia.Combinatorics.WitnessRigidity.ProfileLiftExample46
import Mettapedia.Combinatorics.WitnessRigidity.ProfileLiftExample21

/-!
# A common balanced cut over all fields for every sufficiently large size
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProfileLift
open Finset DynamicCover Profile ColourBias TreeBias BranchCount
open scoped Classical

universe u

open Filter

theorem explicit_rate :
    ∀ᶠ n : ℕ in atTop, ∃ G : Graph, Fintype.card G.A = n/2 ∧
      Fintype.card G.B = n - n/2 ∧ Enough.{u} G ((128558/100000)^n) :=
  rate46 (by norm_num) (by norm_num)

theorem comparison : (3/2:ℝ)^8 < (128558/100000)^13 := by norm_num

end Mettapedia.Combinatorics.WitnessRigidity.ProfileLift
