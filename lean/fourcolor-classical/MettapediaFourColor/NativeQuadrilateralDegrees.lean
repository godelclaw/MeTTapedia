import MettapediaFourColor.NativeQuadrilateralGraph
import MettapediaFourColor.NativeSimpleRealization
import MettapediaFourColor.TriangularFlipHubAdjacency

/-!
# Exact native degrees of a quadrilateral diagonal filling

Every old vertex keeps its native disk degree and gains one dart exactly
at each actual diagonal endpoint. The temporary outer apex cancels from
the count. This identity retains native edge multiplicities and does not
assume that the filled map is endpoint-simple.
-/
namespace FourColor.NativeQuadrilateralDegrees

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open TriangularDiskDouble EulerianSphere NativeQuadrilateralFilling

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (disk : DiskGeometry R) (simple : NativeSimpleCore.Simple R)
  (four : (orbitFaceDarts R (outer R)).card = 4) (d : OuterDart R)

local instance : Fintype (NativeDiskCone.Vertex R) :=
  FinsetCoe.fintype (NativeDiskCone.vertices R)

local notation "S" => cone R disk simple four
local notation "g" => cone_geometry R disk simple four
local notation "f" => cone_four R disk simple four d
local notation "s" => cone_simple R disk simple four d
local notation "e" => NativeQuadrilateralGraph.endpoint R disk simple four d

theorem endpoint_one : e 1 = R.vertOf d.val := by
  apply NativeDiskCone.old_injective R
  rw [NativeQuadrilateralGraph.endpoint_value R disk simple four d 1 (by decide)]
  rfl

theorem degree (v : Vertex R disk simple four d) :
    EulerianSphere.degree (map R disk simple four d) v =
      EulerianSphere.degree R (NativeQuadrilateralGraph.label R disk simple four d v) +
        (if e 2 = NativeQuadrilateralGraph.label R disk simple four d v then 1 else 0) +
        (if e 3 = NativeQuadrilateralGraph.label R disk simple four d v then 1 else 0) := by
  let w := NativeQuadrilateralGraph.label R disk simple four d v
  have label : NativeDiskCone.old R w = v.val :=
    NativeQuadrilateralGraph.labelled R disk simple four d v
  have compare (j : Fin 4) (nonzero : j ≠ 0) :
      TriangularFlip.corner (S) (spoke R d) j = v.val ↔ e j = w := by
    rw [← NativeQuadrilateralGraph.endpoint_value R disk simple four d j nonzero,← label]
    exact (NativeDiskCone.old_injective R).eq_iff
  have originalAdj : (rotationPrimalGraph (S)).Adj (NativeDiskCone.apex R) v.val ↔
      boundary R w := by
    rw [← label]
    simpa only [cone,EulerianSimpleColouring.primal] using NativeDiskCone.apex_adj R w
  have lost : v.val ≠ TriangularFlip.corner (S) (spoke R d) 1 ↔ w ≠ e 1 := by
    constructor
    · intro away same
      exact away ((compare 1 (by decide)).mpr same.symm).symm
    · intro away same
      exact away ((compare 1 (by decide)).mp same.symm).symm
  have adjacency : (rotationPrimalGraph (QuadrilateralHoleFilling.peeled (S) (spoke R d) g
      f s)).Adj ((S).vertOf (spoke R d)) v.val ↔ boundary R w ∧ w ≠ e 1 := by
    exact (TriangularFlipHubAdjacency.adjacent_iff (S) (spoke R d) g
      (QuadrilateralHoleFilling.distinct (S) (spoke R d) g f s) s v.val).trans
        (and_congr originalAdj lost)
  have oldDegree : EulerianSphere.degree (S) v.val = EulerianSphere.degree R w +
      (if boundary R w then 1 else 0) := by
    rw [← label,EulerianSimpleColouring.degree]
    exact ((NativeDiskCone.graph R).degree_instance_independent _ _ _).trans
      ((NativeDiskCone.old_degree R w).trans (congrArg
        (fun n => n + (if boundary R w then 1 else 0))
        (((rotationPrimalGraph R).degree_instance_independent _ _ _).trans
          (NativeSimpleRealization.degree R simple w))))
  have balance := QuadrilateralHoleFilling.degree_balance (S) (spoke R d) g f s v
  simp only [adjacency,compare 1 (by decide),compare 2 (by decide),compare 3 (by decide),oldDegree]
    at balance
  have boundaryOne : boundary R (e 1) := by
    rw [endpoint_one]
    exact ⟨d.val,d.property,rfl⟩
  have cancellation : (if boundary R w ∧ w ≠ e 1 then 1 else 0) +
      (if e 1 = w then 1 else 0) = (if boundary R w then 1 else 0) := by
    by_cases atOne : e 1 = w
    · have onBoundary : boundary R w := atOne ▸ boundaryOne
      simp [atOne,onBoundary]
    · have other : w ≠ e 1 := fun same => atOne same.symm
      rw [ite_eq_right atOne,Nat.add_zero]
      by_cases onBoundary : boundary R w
      · rw [ite_eq_left ⟨onBoundary,other⟩,ite_eq_left onBoundary]
      · rw [ite_eq_right (fun h => onBoundary h.1),ite_eq_right onBoundary]
  change EulerianSphere.degree (map R disk simple four d) v +
      (if boundary R w ∧ w ≠ e 1 then 1 else 0) + (if e 1 = w then 1 else 0) =
    (EulerianSphere.degree R w + (if boundary R w then 1 else 0)) +
      (if e 2 = w then 1 else 0) + (if e 3 = w then 1 else 0) at balance
  change EulerianSphere.degree (map R disk simple four d) v =
    EulerianSphere.degree R w + (if e 2 = w then 1 else 0) + (if e 3 = w then 1 else 0)
  omega

end
end FourColor.NativeQuadrilateralDegrees
