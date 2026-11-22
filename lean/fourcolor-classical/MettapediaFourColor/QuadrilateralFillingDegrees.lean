import MettapediaFourColor.NativeQuadrilateralDegrees
import MettapediaFourColor.QuadrilateralDiagonalPorts

/-!
# Ordered old vertices and exact degrees in both diagonal fillings

The whole vertex equivalence names every filled-map vertex by its original
disk vertex. Only the two named opposite ports gain a dart. Adjacency keeps
the whole disk and adds exactly that diagonal.
-/
namespace FourColor.QuadrilateralFillingDegrees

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
  (four : (orbitFaceDarts R (outer R)).card = 4) (ports : Fin 4 ↪ V)
  (boundaryPorts : ∀ v, boundary R v ↔ ∃ i, ports i = v)
  (edges : ∀ i j, (rotationPrimalGraph R).Adj (ports i) (ports j) ↔ (cycleGraph 4).Adj i j)

local notation "o" => QuadrilateralDiagonalPorts.outerDart R ports boundaryPorts
local notation "S" i => QuadrilateralDiagonalPorts.filling R disk simple four ports boundaryPorts i

def point (i : Fin 4) (v : V) : Vertex R disk simple four (o i) :=
  (NativeQuadrilateralGraph.equiv R disk simple four (o i)).symm v

theorem label_point (i : Fin 4) (v : V) :
    NativeQuadrilateralGraph.label R disk simple four (o i)
      (point R disk simple four ports boundaryPorts i v) = v :=
  (NativeQuadrilateralGraph.equiv R disk simple four (o i)).apply_symm_apply v

theorem point_injective (i : Fin 4) :
    Function.Injective (point R disk simple four ports boundaryPorts i) :=
  (NativeQuadrilateralGraph.equiv R disk simple four (o i)).symm.injective

theorem point_surjective (i : Fin 4) :
    Function.Surjective (point R disk simple four ports boundaryPorts i) :=
  (NativeQuadrilateralGraph.equiv R disk simple four (o i)).symm.surjective

include edges in
theorem degree (i : Fin 4) (v : V) :
    EulerianSphere.degree (S i) (point R disk simple four ports boundaryPorts i v) =
      EulerianSphere.degree R v + (if ports (i-1) = v then 1 else 0) +
        (if ports (i+1) = v then 1 else 0) := by
  have count := NativeQuadrilateralDegrees.degree R disk simple four (o i)
    (point R disk simple four ports boundaryPorts i v)
  simp only [label_point] at count
  rcases QuadrilateralDiagonalPorts.endpoints R disk simple four ports boundaryPorts edges i with
    ⟨first,second⟩ | ⟨first,second⟩
  · simpa only [first,second] using count
  · simp only [first,second] at count
    convert count using 1
    omega

include edges in
theorem adjacent (i : Fin 4) (u v : V) :
    (rotationPrimalGraph (S i)).Adj (point R disk simple four ports boundaryPorts i u)
      (point R disk simple four ports boundaryPorts i v) ↔
    (rotationPrimalGraph R).Adj u v ∨
      (u = ports (i-1) ∧ v = ports (i+1)) ∨
      (u = ports (i+1) ∧ v = ports (i-1)) := by
  have law : (rotationPrimalGraph (S i)).Adj
      (point R disk simple four ports boundaryPorts i u)
      (point R disk simple four ports boundaryPorts i v) ↔
      (NativeQuadrilateralGraph.graph R disk simple four (o i)).Adj u v :=
    (NativeQuadrilateralGraph.iso R disk simple four (o i)).symm.map_rel_iff
  rcases QuadrilateralDiagonalPorts.endpoints R disk simple four ports boundaryPorts edges i with
    ⟨first,second⟩ | ⟨first,second⟩
  · simpa only [NativeQuadrilateralGraph.graph,first,second] using law
  · simp only [NativeQuadrilateralGraph.graph,first,second] at law
    exact law.trans (or_congr Iff.rfl or_comm)

end
end FourColor.QuadrilateralFillingDegrees
