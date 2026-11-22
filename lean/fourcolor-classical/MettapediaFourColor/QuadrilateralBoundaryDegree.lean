import MettapediaFourColor.QuadrilateralDiagonalPorts
import MettapediaFourColor.NativeThreeNeighbours
import MettapediaFourColor.NativeSimpleRealization

/-!
# Every port of an induced quadrilateral disk has degree at least three

A two-valent boundary port would become three-valent after the geometric
cone. Its two old cycle neighbours would then be adjacent in the sphere,
contradicting the absence of a diagonal in the original boundary graph.
-/
namespace FourColor.QuadrilateralBoundaryDegree

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open TriangularDiskDouble EulerianSphere NativeQuadrilateralFilling

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (disk : DiskGeometry R) (simple : NativeSimpleCore.Simple R)
  (four : (orbitFaceDarts R (outer R)).card = 4) (ports : Fin 4 ↪ V)
  (boundaryPorts : ∀ v, boundary R v ↔ ∃ i, ports i = v)
  (edges : ∀ i j, (rotationPrimalGraph R).Adj (ports i) (ports j) ↔ (cycleGraph 4).Adj i j)

local instance : Fintype (NativeDiskCone.Vertex R) :=
  FinsetCoe.fintype (NativeDiskCone.vertices R)

include disk simple four boundaryPorts edges in
theorem minimum (i : Fin 4) : 3 ≤ degree R (ports i) := by
  by_contra short
  have two : degree R (ports i) = 2 := by
    have lower := disk.minimum (ports i)
    omega
  have oldDegree : (rotationPrimalGraph R).degree (ports i) = 2 :=
    ((rotationPrimalGraph R).degree_instance_independent _ _ _).trans
      ((NativeSimpleRealization.degree R simple _).trans two)
  have coneDegree := NativeDiskCone.old_degree R (ports i)
  rw [oldDegree,ite_eq_left ((boundaryPorts _).mpr ⟨i,rfl⟩)] at coneDegree
  let S := cone R disk simple four
  have three : degree S (NativeDiskCone.old R (ports i)) = 3 := by
    rw [EulerianSimpleColouring.degree]
    exact coneDegree
  have near (j : Fin 4) (adjacent : (cycleGraph 4).Adj i j) :
      (rotationPrimalGraph S).Adj (NativeDiskCone.old R (ports i))
        (NativeDiskCone.old R (ports j)) := by
    have oldEdge := (NativeDiskCone.old_adj R _ _).mpr ((edges i j).mpr adjacent)
    simpa only [S,cone,EulerianSimpleColouring.primal] using oldEdge
  have previous : (cycleGraph 4).Adj i (i-1) := by fin_cases i <;> decide +kernel
  have next : (cycleGraph 4).Adj i (i+1) := by fin_cases i <;> decide +kernel
  have different : NativeDiskCone.old R (ports (i-1)) ≠
      NativeDiskCone.old R (ports (i+1)) := by
    intro same
    have indices := ports.injective (NativeDiskCone.old_injective R same)
    fin_cases i <;> exact (by decide : ¬ ((_ : Fin 4) = _)) indices
  have joined := NativeThreeNeighbours.adjacent S (cone_geometry R disk simple four)
    three (near _ previous) (near _ next) different
  have coneJoined : (NativeDiskCone.graph R).Adj
      (NativeDiskCone.old R (ports (i-1))) (NativeDiskCone.old R (ports (i+1))) := by
    simpa only [S,cone,EulerianSimpleColouring.primal] using joined
  have impossible := (edges (i-1) (i+1)).mp ((NativeDiskCone.old_adj R _ _).mp coneJoined)
  fin_cases i <;> exact (by decide : ¬ (cycleGraph 4).Adj _ _) impossible

end
end FourColor.QuadrilateralBoundaryDegree
