import MettapediaFourColor.NativeQuadrilateralBoundaryOrder
import MettapediaFourColor.GraphTraceSymmetry

/-!
# Ordered four-port Kempe closure is supplied by actual disk geometry

The actual facial order agrees with the named induced quadrilateral up
to reversal and recentering. Transporting the whole boundary relation
therefore retains complete colouring witnesses in the original port order.
-/
namespace FourColor.NativeQuadrilateralTraceClosure

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open TriangularDiskDouble EulerianSphere KempeBoundarySplit

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (disk : DiskGeometry R)
  (simple : NativeSimpleCore.Simple R)
  (four : (orbitFaceDarts R (outer R)).card = 4)
  (ports : Fin 4 ↪ V)
  (boundaryPorts : ∀ v, boundary R v ↔ ∃ i, ports i = v)
  (edges : ∀ i j, (rotationPrimalGraph R).Adj (ports i) (ports j) ↔ (cycleGraph 4).Adj i j)

include disk simple four boundaryPorts edges in
theorem closed : KempeClosed (GraphTrace (rotationPrimalGraph R) (List.ofFn ports)) := by
  let root := NativeQuadrilateralBoundaryOrder.root R ports boundaryPorts
  have actual := NativeDiskTraceClosure.closed R simple disk root
    (QuadrilateralDiagonalPorts.outerDart R ports boundaryPorts 0).property
  rcases NativeQuadrilateralBoundaryOrder.ordered R disk four ports boundaryPorts edges
      with forward | backward
  · rwa [forward] at actual
  · rw [backward] at actual
    have reversed := GraphTraceSymmetry.reverse_closed (rotationPrimalGraph R)
      [ports 0,ports 3,ports 2,ports 1] actual
    have rotated := GraphTraceSymmetry.rotate_closed (rotationPrimalGraph R)
      [ports 0,ports 3,ports 2,ports 1].reverse 3 reversed
    simpa [List.ofFn_succ] using rotated

end
end FourColor.NativeQuadrilateralTraceClosure
