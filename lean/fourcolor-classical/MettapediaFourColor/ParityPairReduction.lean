import MettapediaFourColor.FourFoldParityDefects
import MettapediaFourColor.FourFoldFourColouring
import MettapediaFourColor.EulerianColouring

/-!
# A native reduction from a paired degree-parity defect to Eulerian geometry

The geometric domain specifies a four-valent hub, a distinct nonadjacent
opposite pair, equal degree parity at that pair, and even degrees away
from it. These conditions supply an Eulerian smaller map. Four-colouring
reconstruction retains the complete shared exterior witness.
-/

namespace FourColor.ParityPairReduction

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianFourStar

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4) (minimum : ∀ v, 3 ≤ degree R v)
  (legal : LegalPair R d)
  (paired : Even (degree R (neighbour R d 0) + degree R (neighbour R d 2)))
  (away : ∀ v, v ≠ neighbour R d 0 → v ≠ neighbour R d 2 → Even (degree R v))

include geometry four minimum legal paired away

theorem reduction :
    Geometry (reduced R d geometry four minimum legal) ∧
    EvenDegrees (reduced R d geometry four minimum legal) ∧
    Fintype.card (reduced R d geometry four minimum legal).D + 12 = Fintype.card R.D ∧
    (∀ C : (rotationPrimalGraph (reduced R d geometry four minimum legal)).Coloring (Fin 4),
      ∃ D : (rotationPrimalGraph R).Coloring (Fin 4),
        ∀ v, v ≠ R.vertOf d → D v = C (vertexLabel R d legal v)) :=
  ⟨sphere_reduced R d geometry four minimum legal,
    FourFoldParityDefects.even_reduced R d geometry four minimum legal paired away,
    reduced_dart_count R d geometry four minimum legal,
    FourFoldFourColouring.reconstruct R d geometry four minimum legal⟩

theorem four_colourable : (rotationPrimalGraph R).Colorable 4 := by
  have smaller := EulerianColouring.four_colourable (reduced R d geometry four minimum legal)
    (sphere_reduced R d geometry four minimum legal)
    (FourFoldParityDefects.even_reduced R d geometry four minimum legal paired away)
  obtain ⟨C,_⟩ := FourFoldFourColouring.reconstruct R d geometry four minimum legal smaller.some
  exact ⟨C⟩

end
end FourColor.ParityPairReduction
