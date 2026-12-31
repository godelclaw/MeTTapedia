import MettapediaFourColor.StraightConfluenceDisk
import MettapediaFourColor.LocalPortConfluenceAssemble
import MettapediaFourColor.LocalPortConfluenceGain

/-!
# Moving a unique conflict through a pair of hexagons

Choose four consecutive neighbours P,A,B,Q of H, of degrees
five, six, six and five. V is the opposite neighbour of H.
The complete fields open at HP, AB or HQ correspond bijectively
to those open at HV in every closed class without a full colouring.
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood
attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (geo : WheelGeometricDomain.Data (Port.Height.Flood.turn D sph uniq))

local notation "H" => (dual D sph)
local notation "R" => (Port.Height.Flood.turn D sph uniq)

include g geo

open Port.Dual.Rolling.Confluence

variable {h : Face D} {b : Fin 7 → Face D} (rim : RimAt (Port.Height.Flood.turn D sph uniq) h b)
  (dx : (dual D sph).degree (b 0) = 5)
  (dy : (dual D sph).degree (b 1) = 6)
  (dm : (dual D sph).degree (b 2) = 6)
  (dz : (dual D sph).degree (b 3) = 5)
include rim dx dy dm dz

theorem confluence_count {P : (Face D → Ink) → Prop}
    (fail : Rolling.Failure (erase H (inner (centres h b))) H P) :
    Moment.count P H h (b 5) =
      Moment.count P H h (b 0) + Moment.count P H (b 1) (b 2) + Moment.count P H h (b 3) := by
  obtain ⟨z,rows,_,e₈,_⟩ := read_rows geo rim dx dy dm dz
  have disk : PlanarCuts (erase H (inner (centres h b))) z := by
    simpa only [zero_add] using merge_disk D sph uniq g geo rows 0
  rw [← e₈]
  exact Rolling.Confluence.merge (rows.real geo) disk (fun i j _ _ e => rows.ext geo e) fail

theorem confluence_exchange {P : (Face D → Ink) → Prop}
    (fail : Rolling.Failure (erase H (inner (centres h b))) H P) :
    let E := erase H (inner (centres h b))
    ∃ e : Sources P H h (b 0) (b 1) (b 2) (b 3) ≃ Fibre P H h (b 5),
      ∀ t, Vertex.Route E (readField t) (e t).val ∧ Vertex.Route E (e t).val (readField t) :=
  assemble fail fun _ no => (split_iff ..).mpr
    (confluence_count D sph uniq g geo rim dx dy dm dz no)

theorem confluence_route {p : Face D → Ink}
    (start : Defect H h (b 0) p ∨ Defect H (b 1) (b 2) p ∨ Defect H h (b 3) p) :
    let E := erase H (inner (centres h b))
    ∃ w, Vertex.Route E p w ∧ (Vertex.Proper H w ∨ Defect H h (b 5) w) := by
  let E := erase H (inner (centres h b))
  by_cases ok : ∃ w, Vertex.Route E p w ∧ Vertex.Proper H w
  · obtain ⟨w,r,k⟩ := ok
    exact ⟨w,r,.inl k⟩
  have fail : Rolling.Failure E H (Vertex.Route E p) :=
    ⟨.orbit _ _,fun w r k => ok ⟨w,r,k⟩⟩
  obtain ⟨e,_⟩ := confluence_exchange D sph uniq g geo rim dx dy dm dz fail
  have src : Nonempty (Sources (Vertex.Route E p) H h (b 0) (b 1) (b 2) (b 3)) := by
    rcases start with x|x|x
    · exact ⟨.inl (.inl ⟨p,x,.refl⟩)⟩
    · exact ⟨.inl (.inr ⟨p,x,.refl⟩)⟩
    · exact ⟨.inr ⟨p,x,.refl⟩⟩
  obtain ⟨t⟩ := src
  exact ⟨_,(e t).property.2,.inr (e t).property.1⟩

end
end Sphere
end FourColor.Augment.Local.Straight
