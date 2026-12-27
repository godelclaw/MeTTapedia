import MettapediaFourColor.StraightBalanceGain
import MettapediaFourColor.StraightAllContacts

/-!
# Every five-six contact forces both readings on a least counterexample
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
local instance readingEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance readingAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj := Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance readingSet {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance readingFaces : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

theorem opposite_readings {x y : OrbitFace (original A small pt).toRotationSystem}
    (five : (ReferenceEvenWheelExclusion.dualGraph A small pt).degree x = 5)
    (six : (ReferenceEvenWheelExclusion.dualGraph A small pt).degree y = 6)
    (edge : (ReferenceEvenWheelExclusion.dualGraph A small pt).Adj x y) :
    ∃ (s : Strip (ReferenceEvenWheelExclusion.dualGraph A small pt) 1) (t : s.Seat),
      s.c 0 = x ∧ s.c 1 = y ∧ (∃ q, Port.Vertex.Proper s.quotient q) ∧
      Balanced (s.window t) ∧
      ∀ q, Port.Vertex.Proper s.quotient q → s.Alternative t q := by
  let D := original A small pt
  let sm := native A small pt
  have geo := Port.Wheel.Native.geometry D sm
  obtain ⟨s,rfl,rfl,t,a,b⟩ := oriented_contact geo five six edge
  have frame : s.Facing (rotation D sm) := ⟨a,b⟩
  have disk : (s.window t).Disk := by
    let row := (s.window t).rim
    change Port.Dual.PlanarCuts s.opened row
    rw [s.outside]
    exact Port.Dual.Moment.Native.planar_disk D sm (I := s.Inside)
      (.inl rfl) t.middle (fun _ m => m.imp_right fun h => by rw [h];exact t.middle)
      (frame.distinct t geo) (by decide) (Strip.Facing.outer t) (frame.sector t)
      (fun _ _ _ => frame.account t)
  obtain ⟨p,h⟩ := s.paint geo (EvenWheelExteriorConnected.ambient_connected D sm)
    (Port.Region.supply A small pt)
  obtain ⟨q,ok,_⟩ := s.descend p h
  have blocked (r) : ¬s.Finish r := by
    rintro ⟨_,_,f,_⟩
    exact Port.Dual.Moment.Native.impossible D sm f (fun _ _ e => f.valid e)
  refine ⟨s,t,rfl,rfl,⟨q,ok⟩,?_,fun _ valid =>
    (Strip.repair_or_return t disk valid).resolve_left (blocked _)⟩
  intro P stable c
  exact Window.balance disk stable c fun r good _ finish => blocked r (Strip.finish t good finish)

end
end FourColor.Augment.Local.Straight
