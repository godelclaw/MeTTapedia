import MettapediaFourColor.TriangularFlipSimplicity
import MettapediaFourColor.QuadrilateralDiagonalPorts

/-!
# Endpoint-simple diagonal fillings of induced quadrilateral disks

The original disk has no diagonal between opposite ports. Coning and
flipping therefore cannot create parallel native edges. Deleting the
artificial apex preserves endpoint uniqueness on the literal retained
darts, rather than just on the underlying adjacency relation.
-/
namespace FourColor.QuadrilateralFillingSimplicity

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open TriangularDiskDouble EulerianSphere NativeQuadrilateralFilling

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (disk : DiskGeometry R) (simple : NativeSimpleCore.Simple R)
  (four : (orbitFaceDarts R (outer R)).card = 4)

local instance : Fintype (NativeDiskCone.Vertex R) :=
  FinsetCoe.fintype (NativeDiskCone.vertices R)

local notation "S" => cone R disk simple four
local notation "g" => cone_geometry R disk simple four

theorem simple_of_absent (d : OuterDart R)
    (absent : ¬ (rotationPrimalGraph R).Adj
      (NativeQuadrilateralGraph.endpoint R disk simple four d 2)
      (NativeQuadrilateralGraph.endpoint R disk simple four d 3)) :
    NativeSimpleCore.Simple (map R disk simple four d) := by
  have before : NativeSimpleCore.Simple (S) := by
    intro a b source target
    apply SimpleGraph.Dart.ext
    exact Prod.ext source target
  have missing : ¬ (rotationPrimalGraph (S)).Adj
      (TriangularFlip.corner (S) (spoke R d) 2)
      (TriangularFlip.corner (S) (spoke R d) 3) := by
    rw [← NativeQuadrilateralGraph.endpoint_value R disk simple four d 2 (by decide),
      ← NativeQuadrilateralGraph.endpoint_value R disk simple four d 3 (by decide),
      EulerianSimpleColouring.primal,NativeDiskCone.old_adj]
    exact absent
  have after := TriangularFlipSimplicity.simple (S) (spoke R d) g
    (QuadrilateralHoleFilling.distinct (S) (spoke R d) g
      (cone_four R disk simple four d) (cone_simple R disk simple four d)) before missing
  intro a b source target
  apply Subtype.ext
  exact after a.val b.val (congrArg Subtype.val source) (congrArg Subtype.val target)

variable (ports : Fin 4 ↪ V)
  (boundaryPorts : ∀ v, boundary R v ↔ ∃ i, ports i = v)
  (edges : ∀ i j, (rotationPrimalGraph R).Adj (ports i) (ports j) ↔ (cycleGraph 4).Adj i j)

private theorem opposite_nonadjacent (i : Fin 4) :
    ¬ (cycleGraph 4).Adj (i-1) (i+1) := by
  fin_cases i <;> decide +kernel

include edges in
theorem ordered_simple (i : Fin 4) : NativeSimpleCore.Simple
    (QuadrilateralDiagonalPorts.filling R disk simple four ports boundaryPorts i) := by
  apply simple_of_absent
  rcases QuadrilateralDiagonalPorts.endpoints R disk simple four ports boundaryPorts edges i
    with ⟨first,second⟩ | ⟨first,second⟩
  · rw [first,second,edges]
    exact opposite_nonadjacent i
  · rw [first,second,edges]
    exact fun adjacent => opposite_nonadjacent i adjacent.symm

end
end FourColor.QuadrilateralFillingSimplicity
