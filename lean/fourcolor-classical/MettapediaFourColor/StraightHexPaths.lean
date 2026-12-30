import MettapediaFourColor.HexTurnCap
import MettapediaFourColor.StraightHexHalf
import MettapediaFourColor.StraightAxisGain

/-!
# Agreement is required only away from the pentagons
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


variable {r : Face D → F2} (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)

theorem pentagon_cuts : DiskCuts B := by
  intro x z o
  have geo := geometry D sph (unique_edges D sph g six.1) g six
  exact cap_read x z (plate_divides D sph _ g geo (cap_chart o) oneBoundary oneJoined)

/-- When there is no triangle of changed sites, the agreed bits
are retained, including all unmarked exterior sites. -/
theorem merge_path_fields (a : HalfField H l 0) (b : HalfField H r 1)
    (five : ∀ w, Mark l r w → (H).degree w = 5) (no : NoTriple H (Mark l r)) :
    Reserved H (Mark l r) l :=
  merge_paths (geometry D sph (unique_edges D sph g six.1) g six)
    (pentagon_cuts D sph g six) a b five no

open Plate

include all in
theorem four_twins {x : Face D} (branch : Plate.Twins H x) :
    ∃ p, Vertex.Proper H p := by
  let shared := unique_edges D sph g six.1
  let geo := geometry D sph shared g six
  obtain ⟨z,h,b⟩ := Four.pinned geo branch
  have e := Plate.Chart.adj (P := Plate.Four.frame) (c := (0 : Fin 4)) (i := (1 : Fin 10))
    h (by decide +kernel)
  obtain ⟨p,hp⟩ := open_edge D sph g e all
  have start : Vertex.Proper (Four.frame.chartGraph H z) p := by
    intro u v a eq
    exact (hp.2 a.2.2 eq).elim (fun k => a.1 ⟨(0 : Fin 4),k.1.symm⟩)
      (fun k => a.2.1 ⟨(0 : Fin 4),k.2.symm⟩)
  have cut := plate_divides D sph shared g geo h Four.local_chart Four.joined
  obtain ⟨p',_,w⟩ := h.route geo Four.local_chart cut start (possible _ _ Four.covers)
    (Four.works _ (fun i => start (h.sides geo Four.local_chart i)))
  exact ⟨p',w⟩

include all in
/-- On the full residual domain, two one-sided solutions may assign
the pentagons independently, without a spacing or width restriction.
Only the four-pentagon alternative requires the supplied edge fields.
In that case the reconstruction may change the exterior bits. -/
theorem halves_colour (a : HalfField H l 0) (b : HalfField H r 1)
    (five : ∀ w, Mark l r w → (H).degree w = 5) :
    ∃ p, Vertex.Proper H p := by
  have geo := geometry D sph (unique_edges D sph g six.1) g six
  rcases paths_or_twins geo a.1 b.1 five with no | ⟨x,yes⟩
  · obtain ⟨p,hp,_⟩ := merge_path_fields D sph g six a b five no
    exact ⟨p,fun _ _ e => hp _ e⟩
  exact four_twins D sph g six all yes

include all state in
theorem halves_gain (a : HalfField H l 0) (b : HalfField H r 1)
    (five : ∀ w, Mark l r w → (H).degree w = 5) :
    ∃ r, Better G s r := by
  obtain ⟨p,hp⟩ := halves_colour D sph g six all a b five
  exact from_colour D sph g state hp

end
end Sphere
end FourColor.Augment.Local.Straight
