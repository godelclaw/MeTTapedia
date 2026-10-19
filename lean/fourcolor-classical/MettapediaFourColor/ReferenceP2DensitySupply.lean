import MettapediaFourColor.ReferenceP2Exterior
import MettapediaFourColor.DiamondGeometricSupply

/-! # The actual large-face alternative in a reference minimal map

Three pentagonal incidences at one short face cannot all be treated as a
five/six neighbourhood. Either an existing diamond reduction applies, or
the retained edge has an actual opposite face of length at least seven.
The latter observation does not supply a new P2 site or a colouring choice.
-/

namespace FourColor.ReferenceP2DensitySupply

open Mettapedia.GraphTheory.FourColor ReferenceRotationRealization
open GoertzelV24FaceDualConnectedness
open GoertzelV24RotationSystemPrimalGraphBacking GoertzelV24FaceOrbitIncidence
open PentagonalNeighbourSupply ReferenceP2Exterior

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {D : Type} [Fintype D] [DecidableEq D] (G : Hypermap D)
  (minimal : G.MinimalCounterExample) (point : D)

local instance sourceAdj : DecidableRel
    (rotationPrimalGraph (minimalRotation G minimal point)).Adj := Classical.decRel _

/-- The reference's face lower bound and physical minimality supply the
large neighbour. Its root is on the original chosen face, with both
pentagonal flanks retained; no catalogue repair is used. -/
theorem large_neighbour_at_root (short : G.arity point = 5 ∨ G.arity point = 6)
    (three : 2 < (neighbours (backing G minimal point).toRotationSystem
      (dartOrbitFace (backing G minimal point).toRotationSystem
        (markedDart G minimal point))).card) :
    ∃ d : (backing G minimal point).toRotationSystem.D,
      dartOrbitFace (backing G minimal point).toRotationSystem d =
        dartOrbitFace (backing G minimal point).toRotationSystem (markedDart G minimal point) ∧
      7 ≤ size (backing G minimal point).toRotationSystem d.symm ∧
      Flanked (backing G minimal point).toRotationSystem d := by
  apply DiamondGeometricSupply.large_neighbour_of_three_minimal
    (backing G minimal point) (minimal_graphbacked G minimal point)
    (backed_face_lower G minimal point)
  · simpa only [orbitFaceDarts_dartOrbitFace_eq_faceOrbit,
      backed_face_card G minimal point point] using short
  · exact three

end
end FourColor.ReferenceP2DensitySupply
