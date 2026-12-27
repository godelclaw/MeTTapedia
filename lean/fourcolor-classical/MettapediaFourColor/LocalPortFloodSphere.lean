import MettapediaFourColor.LocalPortFloodLinks
import MettapediaFourColor.LocalPortWheelDivision
import MettapediaFourColor.LocalPortChamberNative

/-!
# The punctured disks on an actual cubic sphere
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open EvenWheelBoundaryReading
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance perimeterNeighbours {B : Type*} [Finite B] (H : SimpleGraph B) (v : B) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)


abbrev dual := ActualDualRotation.graph D.toRotationSystem
  (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sph)

abbrev turn := ActualDualRotation.data D.toRotationSystem
  (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sph) uniq

abbrev wire := ActualDualRotation.darts D.toRotationSystem
  (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sph) uniq

theorem connected : (dual D sph).Connected := by
  have eq : dual D sph = GoertzelV24PrimalCycleFacialBond.orbitFaceDualGraph D := by
    ext a b
    exact ActualDualRotation.dual_adj_iff _ _
  rw [eq]
  exact GoertzelV24PrimalCycleFacialBond.orbitFaceDualGraph_connected D sph

include g in
theorem disks (geo : WheelGeometricDomain.Data (turn D sph uniq)) : Disks (dual D sph) := by
  intro u
  obtain ⟨_,e,t,_⟩ := ((dual D sph).degree_pos_iff_exists_adj u).mp
    (lt_of_lt_of_le (by decide : 0 < 5) (geo.minimum_degree u))
  have h : e ∈ rim D u := (Dual.on_rim _).mpr t
  have nz : NeZero (rim D u).card := ⟨(Finset.card_pos.mpr ⟨e,h⟩).ne'⟩
  let _ := nz
  obtain ⟨d,q,_⟩ := index (D := D) ((Dual.on_rim _).mp h) rfl
  refine ⟨_,nz,_,disk D u,?_,?_,q.planar sph g⟩
  · rintro a ⟨m,l,rfl⟩
    obtain ⟨i,rfl⟩ := q.onto m ((Dual.on_rim _).mpr l)
    exact ⟨i,rfl⟩
  intro a b e r t
  exact ⟨r,t,e.ne,e⟩

include g in
theorem actual (geo : WheelGeometricDomain.Data (turn D sph uniq)) : Surface (dual D sph) :=
  ⟨disks D sph uniq g geo,connected D sph,around geo,twice geo⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
