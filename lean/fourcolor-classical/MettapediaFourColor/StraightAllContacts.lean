import MettapediaFourColor.StraightSplit
import MettapediaFourColor.LocalPortRegionSupply
import MettapediaFourColor.LocalPortMomentNative

/-!
# Every five-six edge forces the three paths in a least counterexample

For each contact the paired quotient has at least one proper colouring.
Test every one of its colourings on the reopened exterior.
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence ReferenceEvenWheelExclusion
open MinimalExceptionalEmbedding (rotation)
open EvenWheelBoundaryReading (Index petal)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
local instance contactEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance contactAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj := Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance contactSet {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance contactFaces : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

theorem all_contacts {x y : OrbitFace (original A small pt).toRotationSystem}
    (five : (ReferenceEvenWheelExclusion.dualGraph A small pt).degree x = 5)
    (six : (ReferenceEvenWheelExclusion.dualGraph A small pt).degree y = 6)
    (edge : (ReferenceEvenWheelExclusion.dualGraph A small pt).Adj x y) :
    ∃ (s : Strip (ReferenceEvenWheelExclusion.dualGraph A small pt) 1) (t : s.Seat),
      s.c 0 = x ∧ s.c 1 = y ∧ (∃ q, Port.Vertex.Proper s.quotient q) ∧
      ∀ q, Port.Vertex.Proper s.quotient q → s.Tests t q := by
  let D := original A small pt
  let sm := native A small pt
  have geo := Port.Wheel.Native.geometry D sm
  obtain ⟨s,a,b,t⟩ := contact geo five six edge
  obtain ⟨p,h⟩ := s.paint geo (EvenWheelExteriorConnected.ambient_connected D sm)
    (Port.Region.supply A small pt)
  obtain ⟨q,ok,_⟩ := s.descend p h
  refine ⟨s,t,a,b,⟨q,ok⟩,?_⟩
  intro r valid
  by_contra miss
  obtain ⟨_,g,_⟩ := Strip.obtain_colour t valid miss
  exact Port.Dual.Moment.Native.impossible D sm g (fun _ _ h => g.valid h)

end
end FourColor.Augment.Local.Straight
