import MettapediaFourColor.LocalPortDoubleRead
import MettapediaFourColor.LocalPortTieDisk
import MettapediaFourColor.LocalPortTieRule

/-!
# Four consecutive fives around a seven

The four-petal test uses a single colouring on all three regions,
then whole Kempe exchanges on the joint exterior. Only the native
exclusion supplies a smaller colouring from full planar minimality.
-/
namespace FourColor.Augment.Local.Port.Wheel.Fan.Tie
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {x : V} {P Y : Index 2 → V}
namespace Double

local notation "H" => Moment.erase G (cut x P)

theorem restore [Finite V] (b : Row G x P Y)
    (disk : PlanarCuts H (ring P Y)) {p : V → Ink}
    (j : Region.Paints G (patch x P Y) p) :
    ∃ q c, Vertex.Route H p q ∧ Vertex.Proper G c ∧ ∀ v, ¬cut x P v → c v = q v := by
  obtain ⟨f,s,h⟩ := read b j disk
  have ok := Vertex.route_proper (exterior b j) s
  obtain ⟨q,t,r⟩ := solve h disk f ok rfl
  obtain ⟨c,hc,kept⟩ := b.restore (Vertex.route_proper ok t) r
  exact ⟨q,c,s.trans t,hc,kept⟩

theorem colour [Finite V] [G.LocallyFinite] {R : Data G} (b : Row G x P Y)
    (geo : WheelGeometricDomain.Data R) (con : G.Connected) (smaller : Region.Supply G)
    (disk : PlanarCuts H (ring P Y)) : ∃ c : V → Ink, Vertex.Proper G c := by
  obtain ⟨_,j⟩ := stock b geo con smaller
  obtain ⟨_,c,_,ok,_⟩ := restore b disk j
  exact ⟨c,ok⟩

end Double
end
end FourColor.Augment.Local.Port.Wheel.Fan.Tie

namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence ReferenceEvenWheelExclusion
open MinimalExceptionalEmbedding (rotation)
open EvenWheelBoundaryReading (Index petal)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
local instance doubleFanEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance doubleFanAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance doubleFanN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance doubleFanF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

theorem four_on_seven (d : (dualGraph A small pt).Dart)
    (degree : (dualGraph A small pt).degree d.fst = 2 + 5)
    (run : ∀ i : Index 2, i.val < 4 → (dualGraph A small pt).degree
      (petal (rotation (original A small pt) (native A small pt)) d i) = 5) : False := by
  let D := original A small pt
  let sm := native A small pt
  have b := Fan.Tie.ordered (Native.geometry D sm) d degree run
  obtain ⟨c,ok⟩ := Fan.Tie.Double.colour b.row (Native.geometry D sm)
    (EvenWheelExteriorConnected.ambient_connected D sm) (Region.supply A small pt)
    (Fan.Tie.disk D sm b)
  let C := PhysicalKempeBoundary.palette.symm ∘ c
  apply ActualDualContract.not_colorable D sm
  refine ⟨fun e => C e.fst,fun e same => ?_,
    fun e => congrArg C ((rotation D sm).vertexRotation_fst e)⟩
  exact ok e.adj (PhysicalKempeBoundary.palette.symm.injective same.symm)

end
end FourColor.Augment.Local.Port.Wheel
