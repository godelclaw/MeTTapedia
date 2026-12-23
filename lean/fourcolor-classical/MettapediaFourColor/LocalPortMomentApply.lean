import MettapediaFourColor.LocalPortMomentExits

/-!
# Three successive fives around a six

Opening the spoke opposite the middle five suffices. The path theorem
takes the actual starting colouring and needs no minimality. The final
application supplies the disks and the one-zero flow on a native map.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {x y h : W} {k : ℕ} [NeZero k] {z : Fin k → W}

namespace Triangle

theorem three [Finite W] [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
    {r : Fin 6 → W} (row : RimAt R h r) (a : G.degree (r 0) = 5)
    (b : G.degree (r 1) = 5) (c : G.degree (r 2) = 5)
    (disks : ∀ z, Rows R (r 0) (r 1) h z → Disks G (r 0) (r 1) h z)
    (small : ∀ t (w : Fin 5 → W), RimAt R t w → Divides (erase G (· = t)) w)
    {p : W → Ink} (start : Defect G h (r 4) p) :
    ∃ q, Vertex.Route (erase G (fourCentres (r 0) (r 1) h (r 2))) p q ∧ Vertex.Proper G q := by
  obtain ⟨z,u,_,t⟩ := glue geo row a b
  have corner : Corner R h (z 4) (r 1) := u.c.order 1
  have d : G.degree (z 4) = 5 := by rw [t]; exact c
  obtain ⟨w,last,left,right⟩ := RimAt.start geo d (Corner.rotate _ geo.triangular corner)
  have f : Corner R h (z 5) (z 4) := u.c.order 2
  rw [t] at f
  have e : z 5 = r 3 := corner_left_unique f (row.order 2)
  have g : Corner R h (z 6) (z 5) := u.c.order 3
  rw [e] at g
  have v : z 6 = r 4 := corner_left_unique g (row.order 3)
  rw [← v] at start
  rw [← t]
  exact opposite geo u (disks _ u) (small _ _ (u.b'.add 4))
    last left right (small _ _ last) start

end Triangle
end
end FourColor.Augment.Local.Port.Dual.Moment

namespace FourColor.Augment.Local.Port.Dual.Moment.Native
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open MinimalExceptionalEmbedding (graph rotation)
open FourColor.Augment.Local.Port.Wheel.Native ExceptionalCoreOrientation

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance turnNeighbours {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sm : GraphBackedVertexMinimalTaitCounterexample D)
  {k : ℕ} [NeZero k] {z : Fin k → Face D} {x y h : Face D}

open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
open PhysicalKempeBoundary (palette)
local instance turnFaces : Fintype (OrbitFace D.toRotationSystem) := Fintype.ofFinite _
local instance turnEq : DecidableEq (OrbitFace D.toRotationSystem) := Classical.typeDecidableEq _

theorem three_gain {r : Fin 6 → Face D} (row : RimAt (rotation D sm) h r)
    (a : (graph D sm).degree (r 0) = 5) (b : (graph D sm).degree (r 1) = 5)
    (c : (graph D sm).degree (r 2) = 5) {s : V → F2} {U : Finset V}
    (state : Narrow G s U) : ∃ t, Better G s t := by
  obtain ⟨z,u,_,t⟩ := Triangle.glue (geometry D sm) row a b
  have corner : Corner (rotation D sm) h (z 4) (r 1) := u.c.order 1
  have d : (graph D sm).degree (z 4) = 5 := by rw [t]; exact c
  obtain ⟨w,last,left,right⟩ := RimAt.start (geometry D sm) d
    (Corner.rotate _ (geometry D sm).triangular corner)
  exact Moment.gain sm.toBridgelessSphericalCubicMapData (H := graph D sm) (fun _ _ => Iff.rfl)
    (geometry_of_minimal D sm) (geometry D sm) u (disks D sm u)
    (rim_disk D sm (u.b'.add 4) (by decide +kernel)) last left right
    (rim_disk D sm last (by decide +kernel)) (fun _ _ e => single_of_minimal D sm e) state

end
end FourColor.Augment.Local.Port.Dual.Moment.Native
