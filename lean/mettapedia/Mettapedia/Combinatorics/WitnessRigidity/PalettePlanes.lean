import Mettapedia.Combinatorics.WitnessRigidity.PaletteSmall

/-!
# Barycentric coordinates of seven colors

Four affinely independent colors give the four coordinate vectors.
The remaining three columns, with repeats allowed, have row sum one
at each column. Each row, sum of two rows or difference of two rows
selects a parallel class of planes.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

abbrev Triple := F × F × F

def samples (p : Triple) : List F := [p.1,p.2.1,p.2.2]

def seen (p : Triple) := p.1 = -1 ∨ p.2.1 = -1 ∨ p.2.2 = -1

def broad (p : Triple) := seen p ∧ (1 ∈ samples p ∨ 2 ≤ (samples p).count (-1))

def together (p r : Triple) := p ≠ r ∧ seen (p+r)

instance (p : Triple) : Decidable (seen p) := by unfold seen; infer_instance
instance (p : Triple) : Decidable (broad p) := by unfold broad; infer_instance
instance (p r : Triple) : Decidable (together p r) := by unfold together; infer_instance

abbrev lastRow (p r s : Triple) : Triple := (1,1,1)-p-r-s

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 5000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem planes : ∀ a : Triple, broad a → ∀ b : Triple, broad b → together a b →
    ∀ c : Triple, broad c → together a c → together b c →
    let d := lastRow a b c
    broad d → together a d → together b d → together c d → False := by
  simp only [Prod.forall]
  decide

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
