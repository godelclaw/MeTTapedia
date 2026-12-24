import MettapediaFourColor.LocalPortPassage
import MettapediaFourColor.LocalPortCirculationNative

/-!
# A necessary order on at least fifteen pentagons

In a reference minimum, list all entrances without repetition.
Each listed face has its short contact, its passage to a high
vertex and a legal start. The order can be chosen so that no
face sends both exits to its own suffix, including itself.
-/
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
local instance orderRefEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance orderRefAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance orderRefN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance orderRefF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _
open FourColor.Augment.Local.Port.Dual GoertzelV24SimpleGraphTaitBridge

theorem entry_order (S : Face (original A small pt) → Prop) :
    ∃ L : List (Face (original A small pt)),
      L.Nodup ∧ L.toFinset = Budget.entries (dualGraph A small pt) ∧
      15 ≤ L.length ∧ (∀ x ∈ L, passage A small pt x) ∧
      Moment.Triple.Removes (rotation (original A small pt) (native A small pt)) S L := by
  obtain ⟨L,distinct,eq,rem⟩ :=
    Moment.Native.order (original A small pt) (native A small pt) S
      (Budget.entries (dualGraph A small pt))
  refine ⟨L,distinct,eq,?_,?_,rem⟩
  · rw [← List.toFinset_card_of_nodup distinct,eq]
    exact entry_count A small pt
  intro x hx
  apply entry_passage
  rw [← eq]
  exact List.mem_toFinset.mpr hx

end
end FourColor.Augment.Local.Port.Wheel
