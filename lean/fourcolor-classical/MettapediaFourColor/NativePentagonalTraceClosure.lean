import MettapediaFourColor.NativePentagonalBoundaryOrder
import MettapediaFourColor.GraphTraceSymmetry

/-!
# Ordered five-port Kempe closure is supplied by actual disk geometry

The actual facial order agrees with the named induced pentagon up
to reversal and recentering. Transporting the whole boundary relation
therefore retains complete colouring witnesses in the original port order.
-/
namespace FourColor.NativePentagonalTraceClosure

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open TriangularDiskDouble EulerianSphere KempeBoundarySplit

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (disk : DiskGeometry R)
  (simple : NativeSimpleCore.Simple R)
  (five : (orbitFaceDarts R (outer R)).card = 5)
  (ports : Fin 5 ↪ V)
  (boundaryPorts : ∀ v, boundary R v ↔ ∃ i, ports i = v)
  (edges : ∀ i j, (rotationPrimalGraph R).Adj (ports i) (ports j) ↔ (cycleGraph 5).Adj i j)

include disk simple five boundaryPorts edges in
theorem closed : KempeClosed (GraphTrace (rotationPrimalGraph R) (List.ofFn ports)) := by
  let root := NativePentagonalBoundaryOrder.root R ports boundaryPorts
  have actual := NativeDiskTraceClosure.closed R simple disk root
    (NativePentagonalBoundaryOrder.outerDart R ports boundaryPorts 0).property
  rcases NativePentagonalBoundaryOrder.ordered R disk five ports boundaryPorts edges
      with forward | backward
  · rwa [forward] at actual
  · rw [backward] at actual
    have reversed := GraphTraceSymmetry.reverse_closed (rotationPrimalGraph R)
      [ports 0,ports 4,ports 3,ports 2,ports 1] actual
    have rotated := GraphTraceSymmetry.rotate_closed (rotationPrimalGraph R)
      [ports 0,ports 4,ports 3,ports 2,ports 1].reverse 4 reversed
    simpa [List.ofFn_succ] using rotated

end
end FourColor.NativePentagonalTraceClosure
