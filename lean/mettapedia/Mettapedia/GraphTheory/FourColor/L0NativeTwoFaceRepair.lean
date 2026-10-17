import Mettapedia.GraphTheory.FourColor.NativeCyclicFive
import Mettapedia.GraphTheory.FourColor.L0TwoFaceMinimumRepair

/-! # Two-face repair with independently supplied native geometry

The original source's geometric admission now supplies both two-sided
facial incidence and cyclic five-edge connectivity. The existing repairs
retain the original full field, actual components and ordered six-port
exterior throughout reconstruction. Larger minimum regions remain open.
-/

namespace Mettapedia.GraphTheory.FourColor.L0NativeTwoFaceRepair

open GoertzelV24OpenTangleComposition GoertzelV24PortTangleGluing
open GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24OrbitFaceTwoSided GoertzelV24TwoEdgeCutMinimality
open L0MinimumMarkedRegion L0MinimumEndFaces L0MinimumPairPositions
open FullereneL0ColourContract FullereneL0Geometry L0ShoreBoundary
open PortTangleKempeHistory
open L0SewnCircuitCount (source outside)
open GoertzelV24PortTanglePhysicalKempeClosure GoertzelV24PortTangleCutParity
open GoertzelV24PhysicalKempeNoncrossingClosure GoertzelV24HexagonPairingTargetAwareBoundary

noncomputable section
set_option autoImplicit false

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (O : OpenTangleData V I (Fin 6))
    (simple : Function.Injective (source O).endpoints)

include simple in
/-- All three two-face positions repair in the actual original exterior
class. Neither cyclic-five nor two-sidedness is an extra input. -/
theorem canonical_pair_repairs
    (initial : Coloring (outside O)) (w : Witness O initial (sector O 2))
    (after : w.after = false)
    (sphere : BridgelessSphericalCubicMapData (source O))
    (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (oldFaces : ∀ d, ((source O).faceOrbit d).card = 5 ∨ ((source O).faceOrbit d).card = 6)
    (five : ((source O).faceOrbit (endDart O)).card = 5)
    (k : Fin 3) (pair : PairAt O w.faces k) :
    ∃ last : Coloring (outside O), History (outside O) initial last ∧
      L0RimCoclosure.Ready (word last) := by
  have cyclic := NativeCyclicFive.cyclic_five O three sphere simple oldFaces
  have two := GoertzelV24BridgelessFaceTwoSided.orbitFacesTwoSided_of_edgeBridgeFree
    (source O) sphere.spherical sphere.primalConnected sphere.vertexRotationCyclic sphere.edgeBridgeFree
  exact L0TwoFaceMinimumRepair.canonical_pair_repairs O simple initial w after sphere two cyclic
    oldFaces five k pair

include simple in
/-- The repair history reconstructs a literal larger-rim colouring in
the same exterior class, using the checked Ready equivalence. -/
theorem canonical_pair_literal_rim
    (initial : Coloring (outside O)) (proper : IsProper initial)
    (w : Witness O initial (sector O 2)) (after : w.after = false)
    (sphere : BridgelessSphericalCubicMapData (source O))
    (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (oldFaces : ∀ d, ((source O).faceOrbit d).card = 5 ∨ ((source O).faceOrbit d).card = 6)
    (five : ((source O).faceOrbit (endDart O)).card = 5)
    (noncrossing : ∀ (c : Coloring (outside O)) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) (outside O)
        (L0AffectedClosedComponent.exteriorCubic O sphere) c hc pair))
    (k : Fin 3) (pair : PairAt O w.faces k) :
    ∃ last : Coloring (outside O), History (outside O) initial last ∧
      IsProper last ∧ Nonempty (Col expanded (word last)) := by
  apply (L0RimCoclosure.class_ready_iff_rim (outside O) (Equiv.refl (Fin 6))
    (L0AffectedClosedComponent.exteriorCubic O sphere) initial proper noncrossing).mp
  exact canonical_pair_repairs O simple initial w after sphere three oldFaces five k pair

include simple in
/-- Permanent avoidance in the admitted native geometry forces at
least three faces, including two distinct pentagons. The obstruction
statement retains the actual class minimum and all six sector readings. -/
theorem trapped_class_supplies_larger_minimum
    (initial : Coloring (outside O))
    (sphere : BridgelessSphericalCubicMapData (source O))
    (noncrossing : ∀ (c : Coloring (outside O)) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) (outside O)
        (L0AffectedClosedComponent.exteriorCubic O sphere) c hc pair))
    (trapped : ∀ last, History (outside O) initial last → ¬ L0RimCoclosure.Ready (word last))
    (proper : IsProper initial)
    (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (oldFaces : ∀ d, ((source O).faceOrbit d).card = 5 ∨ ((source O).faceOrbit d).card = 6)
    (newFaces : ∀ d,
      ((O.composeRotationSystem pentagons (Equiv.refl (Fin 6))).faceOrbit d).card ≤ 6) :
    ∃ w : Witness O initial (sector O 2),
      (∀ next : Witness O initial (sector O 2), w.faces.card ≤ next.faces.card) ∧
      (∀ p : Fin 6, sector O p ∈ w.faces ↔ p = 5) ∧
      (∃ other ∈ w.faces, other ≠ sector O 5 ∧ (orbitFaceDarts (source O) other).card = 5) ∧
      3 ≤ w.faces.card := by
  have cyclic := NativeCyclicFive.cyclic_five O three sphere simple oldFaces
  have two := GoertzelV24BridgelessFaceTwoSided.orbitFacesTwoSided_of_edgeBridgeFree
    (source O) sphere.spherical sphere.primalConnected sphere.vertexRotationCyclic sphere.edgeBridgeFree
  exact L0TwoFaceMinimumRepair.trapped_class_supplies_larger_minimum O simple initial sphere
    noncrossing trapped two proper three oldFaces newFaces cyclic

end
end Mettapedia.GraphTheory.FourColor.L0NativeTwoFaceRepair
