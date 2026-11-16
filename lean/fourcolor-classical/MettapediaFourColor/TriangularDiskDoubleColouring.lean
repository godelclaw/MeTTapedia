import MettapediaFourColor.TriangularDiskDoubleConnected
import MettapediaFourColor.TriangularDiskDoubleParity
import MettapediaFourColor.NativeVertexCycleSupply
import MettapediaFourColor.EulerianColouring

/-!
# Three-colouring an internally even triangular disk

Double the actual disk along its simple outer facial walk. Exact Euler
counts and dart connectedness supply the output's vertex cycles; its
interior and boundary degree laws make it Eulerian. The constructive
Eulerian-sphere theorem gives one complete colouring, which pulls back
along every original edge. No boundary colouring is selected as input.

This is the classical internally even disk criterion reconstructed by
native doubling, not a new Four Colour theorem or a core-extension law.
-/
namespace FourColor.TriangularDiskDouble
open Mettapedia.GraphTheory.FourColor EulerianSphere
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

structure DiskGeometry : Prop where
  connected : (rotationPrimalGraph R).Connected
  cyclic : VertexRotationCyclic R
  euler : (Fintype.card V : ℤ) - Fintype.card E + Fintype.card (OrbitFace R) = 2
  outer_simple : Function.Injective (fun d : OuterDart R => R.vertOf d.val)
  triangles : ∀ f : OrbitFace R, f ≠ outer R → (orbitFaceDarts R f).card = 3
  minimum : ∀ v, 2 ≤ degree R v

theorem geometry (disk : DiskGeometry R) (root : Inner R) :
    Geometry (system R root) := by
  have vertices := covered R root (inner_corners_cover R disk.outer_simple disk.minimum)
  have components := component_count R root disk.cyclic disk.outer_simple disk.minimum disk.connected
  have balance := euler R root disk.outer_simple disk.triangles disk.euler
  exact {
    connected := NativeVertexCycleSupply.primal_connected _ vertices components
    cyclic := NativeVertexCycleSupply.cyclic _ vertices components balance
    euler := balance
    triangles := native_triangles R root disk.triangles }

theorem three_colourable (disk : DiskGeometry R)
    (interior_even : ∀ v, ¬ boundary R v → Even (degree R v)) :
    (rotationPrimalGraph R).Colorable 3 := by
  obtain ⟨root,_⟩ := inner_corners_cover R disk.outer_simple disk.minimum (R.vertOf R.outer)
  obtain ⟨C⟩ := EulerianColouring.three_colourable (system R root)
    (geometry R disk root) (even_degrees R root interior_even)
  exact ⟨pullback R root (edges_have_inner_face R disk.cyclic disk.outer_simple disk.minimum) C⟩

end
end FourColor.TriangularDiskDouble
