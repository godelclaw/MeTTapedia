import MettapediaFourColor.HexTurnJunction
import MettapediaFourColor.StraightHexFactor

/-!
# Agreement of partial palettes yields a complete colouring and strict gain
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood Port.Wheel.Parallel
attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open Surround

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (g : Geometry G) (six : CubicDualInternallySixConnected G)
include g six
local notation "H" => (dual D sph)
local notation "B" => (Port.Height.Flood.turn D sph (unique_edges D sph g (And.left six)))

open Vertex.Exchange Vertex.Exchange.Star.Double
open GoertzelV24TwoDefectParity

open HexTurn

variable {I : Type} {t : I → Fin 8 → Face D}
  {l : Face D → F2} {s : V → F2} {U : Finset V} (state : Narrow G s U)


variable {r : Face D → F2}

theorem merge_induced [Finite I] (h : ArrayOfPairs B t)
    (a : HalfField H l 0) (b : HalfField H r 1) (join : AgreeOff (removed t) l r) :
    Reserved H (fun x => l x ≠ r x) l :=
  h.merge (geometry D sph (unique_edges D sph g six.1) g six)
    (induced_plane D sph g six (h.orient l)) a b join

theorem separate_induced [Finite I] (h : ArrayOfPairs B t) :
    Reserved H (removed t) l ↔ HalfExtension H (removed t) l 0 ∧
      HalfExtension H (removed t) l 1 :=
  h.halves (geometry D sph (unique_edges D sph g six.1) g six)
    (fun p => induced_plane D sph g six (h.orient p))

/-- The caller supplies only the two fields. Pairing, disk
coordinates, alternation and the choices of shades are derived. -/
theorem merge_fives (a : HalfField H l 0) (b : HalfField H r 1)
    (five : ∀ w, l w ≠ r w → (H).degree w = 5) (no : ¬JunctionAt H l r) :
    Reserved H (fun x => l x ≠ r x) l := by
  obtain ⟨d,h,covers⟩ :=
    pairs_of_heads (geometry D sph (unique_edges D sph g six.1) g six) a.1 b.1 five no
  exact merge_induced D sph g six h a b
    (fun w e => Classical.byContradiction fun n => e ((covers w).mpr n))

include state in
theorem merge_fives_gain (a : HalfField H l 0) (b : HalfField H r 1)
    (five : ∀ w, l w ≠ r w → (H).degree w = 5) (no : ¬JunctionAt H l r) :
    ∃ r, Better G s r := by
  obtain ⟨p,hp,_⟩ := merge_fives D sph g six a b five no
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  exact gain_of_tait g state (inc.colour sph g (q := p) (fun _ _ h => hp _ h))

include state in
theorem junction_or_gain (a : HalfField H l 0) (b : HalfField H r 1)
    (five : ∀ w, l w ≠ r w → (H).degree w = 5) :
    (∃ r, Better G s r) ∨ JunctionAt H l r :=
  or_iff_not_imp_right.mpr (merge_fives_gain D sph g six state a b five)

end
end Sphere
end FourColor.Augment.Local.Straight
