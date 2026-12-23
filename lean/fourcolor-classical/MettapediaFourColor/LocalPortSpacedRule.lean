import MettapediaFourColor.LocalPortWheelRule
import MettapediaFourColor.LocalPortSpacing

/-!
# Lifting a strategy with arbitrary spaced marks to the reference map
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
local instance spacedEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance spacedAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance spacedN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance spacedF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _


theorem spaced_rule {n k : ℕ} [NeZero k] (L : Layout n k) (ord : L.Ordered)
    {T : Set (Fin k)} (gap : Layout.Spaced T) (solve : L.Strategy T)
    (d : (dualGraph A small pt).Dart)
    (degree : (dualGraph A small pt).degree d.fst = n + 5)
    (profile : ∀ i : Index n, (dualGraph A small pt).degree
      (petal (rotation (original A small pt) (native A small pt)) d (-i)) = L.width i + 4) :
    False := by
  let D := original A small pt
  let sm := native A small pt
  obtain ⟨_,_,_,_,_,full,_⟩ := L.run (Native.geometry D sm) d degree profile ord gap solve
    (Native.divides D sm L d degree profile ord) (supply A small pt d.fst)
  apply ActualDualContract.not_colorable D sm
  refine ⟨fun e => full e.fst, fun e same => full.valid e.adj same.symm, ?_⟩
  exact fun e => congrArg full ((rotation D sm).vertexRotation_fst e)

end
end FourColor.Augment.Local.Port.Wheel
