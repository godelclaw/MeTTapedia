import MettapediaFourColor.FiveCycleResponses
import MettapediaFourColor.FiveCycleNativeReconstruction

/-!
# An unfilled pentagon admits a reduction without raising any degree
-/
namespace FourColor.FiveCycleChoice

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open TriangularDiskDouble EulerianSphere FourCycleDescent
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (C : cycleGraph 5 ↪g G) (side : OrbitFace rotation.toRotationSystem → Prop)
  (cut : NativeFaceSideRotation.Cut rotation.toRotationSystem side (FiveCycleNativeDisk.cut C))

local notation "R" => rotation.toRotationSystem
local notation "shore" => CycleFaceShores.left rotation (InducedFiveCycleShores.walk C) side
local notation "u" => FiveCycleOrderedInterface.point rotation C side
local notation "trace₀" => Side (G.induce ((shore) : Set V)) (u)

variable (low : ∀ v, 5 ≤ G.degree v)
    (selected : Nonempty {f // side f}) (other : Nonempty {f // ¬ side f})
    (ih : StarSmaller G)

local notation "op" => (fun f => ¬ side f)
local notation "rev" => FiveCycleNativeDegreeSum.reverseCut rotation C side cut
local notation "v₀" => FiveCycleOrderedInterface.point rotation C (op)

variable (unfilled : ¬ ∃ v, G.degree v = 5 ∧ ∀ i, G.Adj v (C i))

include sphere low selected other cut ih unfilled in
theorem reconstruct : G.Colorable 4 := by
  have twice : Nonempty {f // ¬¬ side f} := by simpa only [not_not] using selected
  obtain ⟨pq,qp⟩ := both_responses rotation sphere C side cut low selected other ih
  obtain ⟨a,b,agree⟩ := compatible (u)
    (FiveCycleOrderedInterface.closed rotation sphere C side cut) (v₀)
    (FiveCycleOrderedInterface.closed rotation sphere C (op) (rev))
    (cone_state rotation sphere C side cut low selected other ih unfilled)
    (cone_state rotation sphere C (op) (rev) low other twice ih unfilled) pq qp
  obtain ⟨_,_,field,_,_⟩ := FiveCycleNativeReconstruction.glue rotation sphere C side cut
    a b agree
  let palette : Color ↪ Fin 4 :=
    (Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)).toEmbedding
  exact ⟨G.recolorOfEmbedding palette field⟩

include sphere low ih unfilled in
theorem pentagon : G.Colorable 4 := by
  obtain ⟨l,_width,separates,inside,outside⟩ :=
    NativeSphericalCycleCut.exists_cut rotation sphere
      (fun v => ((by decide : 3 ≤ 5).trans (low v)).trans_eq (G.degree_instance_independent v _ _))
      (InducedFiveCycleShores.walk C) (InducedFiveCycleShores.walk_cycle C)
  exact reconstruct rotation sphere C l
    (fun d => (FiveCycleNativeDisk.cut_member rotation C d).trans (separates d))
    low inside outside ih unfilled

end
end FourColor.FiveCycleChoice
