import MettapediaFourColor.LocalPortPlateContract
import MettapediaFourColor.LocalPortPlateExterior

/-!
# Disks accepting every exterior word

Two neighbours inside the disk at each cell suffice to find an exterior
colouring in an uncrowded core. The word argument then starts without
any condition on the colours inherited from the deleted cells.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Plate
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Height.Flood
open SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

structure Free (P : Plate) : Prop where
  small : P.Contract
  inside : twoInside P
  backInside : twoInside P.back
  cell : Nonempty P.Cell
  all : ∃ picks, P.Covers picks ∧ ∀ w, Proper w → Reaches (Pick.Fills picks) w

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}

def ClosedFree (R : Data G) : Prop :=
  ∀ {P : Plate}, P.Free → ∀ {z}, ¬ Chart P R z

theorem closedFree_of_no (no : ¬Supplies R) : ClosedFree R ∧ ClosedFree (reflect R) :=
  ⟨fun {_} law {_} c => no ⟨_, law.small, _, .inl c⟩,
   fun {_} law {_} c => no ⟨_, law.small, _, .inr c⟩⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Plate
