import MettapediaFourColor.LocalPortTripleNative
import MettapediaFourColor.LocalPortCirculationGain
import MettapediaFourColor.LocalPortDeletionOrder

/-!
# The order obstruction in the actual spherical dual

Every set of faces in a graph-backed minimum must have a complete
deletion order. In particular at two consecutive sixes an exit
pair of fives has no passage back to the original pair.
-/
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

local instance exitNeighbours {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sm : GraphBackedVertexMinimalTaitCounterexample D)
  {k : ℕ} [NeZero k] {z : Fin k → Face D} {x y h : Face D}


open EvenWheelBoundaryReading
open GoertzelV24OrbitFaceCyclicOrder
local instance exitFaces : Fintype (OrbitFace D.toRotationSystem) := Fintype.ofFinite _
local instance exitEq : DecidableEq (OrbitFace D.toRotationSystem) := Classical.typeDecidableEq _

theorem order (S : Face D → Prop) (A : Finset (Face D)) :
    ∃ L : List (Face D), L.Nodup ∧ L.toFinset = A ∧ Triple.Removes (rotation D sm) S L := by
  rcases Triple.order_or_source (atlas D sm) S A with done|⟨w,_,win⟩
  · exact done
  obtain ⟨p,start⟩ := supply D sm w.adj
  obtain ⟨q,_,ok⟩ := win p start
  exact (impossible D sm q ok).elim

variable {S : Face D → Prop} {r t : Fin 6 → Face D}

theorem separate_pairs (f : Triple.Adjacent (rotation D sm) S h r)
    (m : Triple.Second (rotation D sm) S h (r 1) (r 2) t)
    (l : Triple.Thin (graph D sm) S (t 3)) (n : Triple.Thin (graph D sm) S (t 4)) :
    ¬Relation.ReflTransGen (Triple.Passage (rotation D sm) S) (t 3) (r 1) := by
  intro back
  obtain ⟨_,start⟩ := supply D sm (f.row.spoke 4)
  obtain ⟨p,_,ok⟩ := Triple.return_next (atlas D sm) f m l n back start
  exact impossible D sm p ok

end
end FourColor.Augment.Local.Port.Dual.Moment.Native
