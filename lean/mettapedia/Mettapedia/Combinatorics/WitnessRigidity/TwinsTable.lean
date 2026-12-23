import Mettapedia.Combinatorics.WitnessRigidity.TwinsSignature

/-!
# Four necessary comparisons between two readings
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Twins
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace


def pass (a b : Triple) : Bool :=
  fits 1 0 a a && fits 0 0 b a && fits 1 1 (a+b) (a+b) && fits 1 1 a (a+b)

/-- Pick one of the three relations by looking at the two readings. -/
def relation (a b w : Triple) : Prop :=
  if a.1 = a.2.1 ∧ b.1 = b.2.1 then w.1 = w.2.1
  else if a.1 = 0 ∧ b.1 = 0 then w.1 = 0 else w.2.1 = 0

instance (a b w : Triple) : Decidable (relation a b w) := by unfold relation; infer_instance

def valid (a b w : Triple) : Prop :=
  fits 0 1 w b ∨ (fits 1 0 a w ∧ fits 1 0 (a+b) w ∧ fits 1 0 (a-b) w)

instance (a b w : Triple) : Decidable (valid a b w) := by unfold valid; infer_instance

set_option maxHeartbeats 2400000 in
theorem table : ∀ a b : Triple, pass a b → ∀ w : Triple, valid a b w → relation a b w := by
  decide +kernel

end Mettapedia.Combinatorics.WitnessRigidity.Twins
