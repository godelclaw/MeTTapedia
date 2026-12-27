import MettapediaFourColor.StraightFreeTips
import MettapediaFourColor.StraightAllContacts
import MettapediaFourColor.TriangularRotationSphere
import MettapediaFourColor.ReferenceSixStarSupply

/-!
# An alternative at every original five-six contact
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
local instance tipEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance tipAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj := Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance tipSet {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance tipFaces : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

theorem tip_control {x y : OrbitFace (original A small pt).toRotationSystem}
    (five : (ReferenceEvenWheelExclusion.dualGraph A small pt).degree x = 5)
    (six : (ReferenceEvenWheelExclusion.dualGraph A small pt).degree y = 6)
    (edge : (ReferenceEvenWheelExclusion.dualGraph A small pt).Adj x y) :
    ∃ (s : Strip (ReferenceEvenWheelExclusion.dualGraph A small pt) 1) (t : s.Seat),
      s.c 0 = x ∧ s.c 1 = y ∧ (∃ q, Port.Vertex.Proper s.quotient q) ∧
      ∀ q, Port.Vertex.Proper s.quotient q →
        Rigid.Motion s.quotient q ∨
          (s.CompleteControl t (q ∘ s.label) ∧ s.FreeTips t (q ∘ s.label)) := by
  obtain ⟨s,t,a,b,supplied,required⟩ := all_contacts A small pt five six edge
  refine ⟨s,t,a,b,supplied,?_⟩
  intro q ok
  have bad : ¬s.FixedOutside q := fun h =>
    (Strip.test_iff t ok).mpr (required _ ok) (Strip.confined ⟨_,.inl rfl,h⟩)
  have f : (ReferenceEvenWheelExclusion.dualGraph A small pt).degree (s.c 0) = 5 :=
    a.symm ▸ five
  have l : (ReferenceEvenWheelExclusion.dualGraph A small pt).degree (s.c 1) = 6 :=
    b.symm ▸ six
  let D := original A small pt
  let sm := native A small pt
  have geo := Port.Wheel.Native.geometry D sm
  have sphere := TriangularRotationSphere.of_curvature (rotation D sm) geo.triangular
    (EvenWheelExteriorConnected.ambient_connected D sm) geo.cyclic
    (ReferenceSixStarSupply.curvature A small pt)
  have cases := Strip.alternatives t sphere f l ok
  exact (cases.resolve_left bad).imp_right fun c => ⟨c,Strip.independent t ok bad c⟩

end
end FourColor.Augment.Local.Straight
