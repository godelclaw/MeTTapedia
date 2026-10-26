import MettapediaFourColor.TwoChordReflectedModes
import MettapediaFourColor.MixedCapRepair

/-!
# Complete cap witnesses with an ordered reflected mode

The observation is taken from one complete colouring. The existing
uniform repairs supply this observation for each of the four earlier
cap constructors; the twice-exchanged cap uses its two core partitions.
-/

namespace FourColor.CapModeWitness

open SimpleGraph Color CappedAnnulus

abbrev signal := TwoChordReflectedModes.signal
def Profile (A : CapData) (mode : Bool) (C : A.graph.Coloring Color) : Prop :=
  ∀ v c, A.attach false v c → C v = c0 ∨ C v = signal mode (BinaryBoundaryAnnulus.freeIndex c)

structure Witness (A : CapData) (mode : Bool) where
  field : A.graph.Coloring Color
  boundary : Profile A mode field

noncomputable section

def locked (mode : Bool) : Witness TwoChordCap.certified mode :=
  ⟨TwoChordReflectedModes.capField mode,TwoChordReflectedModes.boundary_profile mode⟩

def old (k : MixedCapFamily.Kind) (mode : Bool) : Witness (MixedCapFamily.cap k) mode := by
  let smaller := BinaryBoundaryAnnulus.leftField (signal mode)
    (TwoChordReflectedModes.signal_binary mode)
  let full := Classical.choose (MixedCapFamily.repairs k false smaller)
  have fixed := Classical.choose_spec (MixedCapFamily.repairs k false smaller)
  refine ⟨full,?_⟩
  intro v c attached
  rw [fixed v (MixedCapFamily.unattached k false v c attached)]
  exact BinaryBoundaryAnnulus.left_profile (signal mode)
    (TwoChordReflectedModes.signal_binary mode) _ c
    ((MixedCapFamily.projection k).attach_sound false v c attached)

end
end FourColor.CapModeWitness
