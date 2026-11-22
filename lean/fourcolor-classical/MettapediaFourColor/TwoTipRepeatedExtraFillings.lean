import MettapediaFourColor.TwoTipRepeatedExtraDisks
import MettapediaFourColor.FourCycleFilledShore

/-!
# Repeated-extra wheels supply actual strict spherical shore fillings

The geometric cut supplies both disks, and the uniform cone construction
fills either disk along any actual outer spoke. Each filled sphere omits
at least eight darts of the whole two-tip source. No colouring or restricted
recursive admission is part of this geometric supplier.
-/
namespace FourColor.TwoTipRepeatedExtraFillings

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open TwoTipRepeatedExtraCut TriangularDiskDouble EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (N : TwoTipFourRecognition.Form G) (shared : extra N = otherExtra N)
  (positive : 1 ≤ N.k) (proper : N.k ≤ 3)

local instance (side : OrbitFace N.rotation.toRotationSystem → Prop) :
    DecidableEq (NativeFaceSideRotation.Vertex N.rotation.toRotationSystem side) :=
  Subtype.instDecidableEq
local instance (side : OrbitFace N.rotation.toRotationSystem → Prop) :
    DecidableEq (EulerianDartDeletion.Edge N.rotation.toRotationSystem
      (NativeFaceSideRotation.keep N.rotation.toRotationSystem side)) := Subtype.instDecidableEq

set_option maxHeartbeats 1000000 in
-- The two complementary constructions unfold retained native carriers.
theorem supplied :
    let C := TwoTipRepeatedExtraShores.cycle N shared positive proper
    ∃ side : OrbitFace N.rotation.toRotationSystem → Prop,
    ∃ cut : NativeFaceSideRotation.Cut N.rotation.toRotationSystem side
      (FourCycleNativeDisk.cut C),
    ∃ reverse : NativeFaceSideRotation.Cut N.rotation.toRotationSystem (fun f => ¬ side f)
      (FourCycleNativeDisk.cut C),
      (∀ d : OuterDart (FourCycleFilledShore.disk N.rotation C side cut),
        Geometry (FourCycleFilledShore.map N.rotation N.sphere C side cut d) ∧
        Nat.card (FourCycleFilledShore.map N.rotation N.sphere C side cut d).D + 8 ≤
          Nat.card G.Dart) ∧
      (∀ d : OuterDart (FourCycleFilledShore.disk N.rotation C (fun f => ¬ side f) reverse),
        Geometry (FourCycleFilledShore.map N.rotation N.sphere C (fun f => ¬ side f) reverse d) ∧
        Nat.card (FourCycleFilledShore.map N.rotation N.sphere C
          (fun f => ¬ side f) reverse d).D + 8 ≤ Nat.card G.Dart) := by
  let C := TwoTipRepeatedExtraShores.cycle N shared positive proper
  obtain ⟨side,cut,reverse,_left,_right,leftSize,rightSize⟩ :=
    TwoTipRepeatedExtraDisks.supplied N shared positive proper
  refine ⟨side,cut,reverse,?_,?_⟩
  · intro d
    refine ⟨FourCycleFilledShore.sphere_geometry N.rotation N.sphere C side cut d,?_⟩
    have count := FourCycleFilledShore.darts N.rotation N.sphere C side cut d
    change Nat.card (FourCycleFilledShore.disk N.rotation C side cut).D + 10 ≤
      Nat.card G.Dart at leftSize
    calc
      _ = (Nat.card (FourCycleFilledShore.disk N.rotation C side cut).D + 2) + 8 :=
        congrArg (fun n => n + 8) count
      _ = Nat.card (FourCycleFilledShore.disk N.rotation C side cut).D + 10 := by omega
      _ ≤ Nat.card G.Dart := leftSize
  · intro d
    refine ⟨FourCycleFilledShore.sphere_geometry N.rotation N.sphere C _ reverse d,?_⟩
    have count := FourCycleFilledShore.darts N.rotation N.sphere C _ reverse d
    change Nat.card (FourCycleFilledShore.disk N.rotation C (fun f => ¬ side f) reverse).D + 10 ≤
      Nat.card G.Dart at rightSize
    calc
      _ = (Nat.card (FourCycleFilledShore.disk N.rotation C
          (fun f => ¬ side f) reverse).D + 2) + 8 := congrArg (fun n => n + 8) count
      _ = Nat.card (FourCycleFilledShore.disk N.rotation C
          (fun f => ¬ side f) reverse).D + 10 := by omega
      _ ≤ Nat.card G.Dart := rightSize

end
end FourColor.TwoTipRepeatedExtraFillings
