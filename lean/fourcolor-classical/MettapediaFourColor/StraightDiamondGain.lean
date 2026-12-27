import MettapediaFourColor.StraightDiamondDisk
import MettapediaFourColor.LocalPortDiamondOverlap
import MettapediaFourColor.LocalPortFloodDivide

/-!
# A gain from a returning comparison on the spherical dual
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


variable {S : Face D → Prop} {h : Face D} {z : Fin 6 → Face D}
  {p : Face D → Ink} {k j : Fin 6}

include g geo

/-- An opening at the unused input suffices. No colouring assumption
on a smaller map or on any of the later edges is needed. -/
theorem diamond_escape (l : Diamond.Site R S h z) (exit : Diamond.Exit j)
    (port : Diamond.Input k) (back : Diamond.Toward R S (l.wire j) (l.wire k))
    (start : Defect H h (z (2 - k)) p) :
    ∃ q, Vertex.Route (erase H S) p q ∧ Vertex.Proper H q :=
  l.returns (diamond_atlas D sph uniq g geo) exit port back start

theorem diamond_move (l : Diamond.Site R S h z) (exit : Diamond.Exit j)
    (port : Diamond.Input k) (start : Defect H h (z k) p) :
    ∃ q, Vertex.Route (erase H S) p q ∧ (Vertex.Proper H q ∨ Defect H h (z j) q) :=
  Diamond.Toward.carry (diamond_atlas D sph uniq g geo) (.through l port exit) start

variable {r : V → F2} {U : Finset V}
  (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) (state : Narrow G r U)

include all state

theorem diamond_gain (ret : Diamond.Return R S) : ∃ q, Better G r q := by
  obtain ⟨_,_,l,j,k,exit,port,back⟩ := ret
  obtain ⟨_,start⟩ := open_edge D sph g (l.row.spoke (2 - k)) all
  obtain ⟨_,_,good⟩ := diamond_escape D sph uniq g geo l exit port back start
  exact from_colour D sph g state good

/-- The other degrees may be arbitrarily large. -/
theorem diamond_petal (row : RimAt R h z)
    (a : (H).degree (z 0) = 5) (m : (H).degree (z 1) = 6) (b : (H).degree (z 2) = 5)
    (sup : (H).degree (z 3) = 5 ∨ (H).degree (z 5) = 5 ∨
      (H).degree (z 4) = 5 ∧ ((H).degree (z 3) = 6 ∨ (H).degree (z 5) = 6)) :
    ∃ q, Better G r q := by
  let C := fun u => u = h ∨ ∃ i, z i = u
  have petals (i) : C (z i) := .inr ⟨i,rfl⟩
  have l : Diamond.Site R C h z := ⟨row,.inl rfl,petals 0,petals 1,petals 2,a,m,b⟩
  exact diamond_gain D sph uniq g geo all state
    (l.local_return geo.triangular (petals 3) (petals 4) (petals 5) sup)

end
end Sphere
end FourColor.Augment.Local.Straight
