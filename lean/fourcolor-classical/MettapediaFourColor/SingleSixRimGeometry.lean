import MettapediaFourColor.SingleDefectDiskChords
import MettapediaFourColor.PuncturedStarGeometry

/-!
# A spherical hub with one rim exception of degree six has a chordless link

Deleting the actual hub gives an indexed triangular disk. Its ordinary
neighbours of degree five become boundary vertices of degree four. The
one exception has disk degree at most five, so the boundary chord theorem
identifies the complete induced rim cycle.
The hub degree is an arbitrary integer at least five.
-/
namespace FourColor.SingleSixRimGeometry

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalOverlap
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) {n : ℕ}
  (cyclic : rotation.IsVertexwiseCyclic) (arity : G.degree d.fst = n + 5)
  (tri : Triangular rotation) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (low : ∀ v, 5 ≤ G.degree v)

include cyclic arity tri sphere low in
theorem supplied_at (bad : Fin (n + 5))
    (ordinary : ∀ a : Fin (n + 5), a ≠ bad →
      G.degree (PuncturedStarReturns.rim rotation d (n := n) a) = 5)
    (tip : G.degree (PuncturedStarReturns.rim rotation d (n := n) bad) ≤ 6)
    (i j : Fin (n + 5)) :
    G.Adj (PuncturedStarReturns.rim rotation d i) (PuncturedStarReturns.rim rotation d j) ↔
      (cycleGraph (n + 5)).Adj i j := by
  let S := (PuncturedStarReturns.data rotation d cyclic arity tri).toRotationSystem
  let C := PuncturedStarGeometry.cap rotation d cyclic arity tri sphere low
  have simple : NativeSimpleCore.Simple S := by
    intro a b source target
    apply SimpleGraph.Dart.ext
    exact Prod.ext source target
  have count (a : Fin (n + 5)) :
      G.degree (PuncturedStarReturns.rim rotation d a) = degree S (C.port a) + 1 := by
    rw [EulerianSimpleColouring.degree]
    have balance := PuncturedStarGeometry.kept_degree d (C.port a)
    have adjacent : G.Adj (C.port a).val d.fst :=
      (EvenWheelBoundaryReading.petal_adjacent rotation d a).symm
    rw [ite_eq_left adjacent] at balance
    exact balance
  have lower : ∀ a : Fin (n + 5), 3 ≤ degree S (C.port a) := by
    intro a
    have balance := count a
    have high := low (PuncturedStarReturns.rim rotation d a)
    omega
  have upper : ∀ a : Fin (n + 5), a ≠ bad → degree S (C.port a) ≤ 4 := by
    intro a away
    have balance := count a
    have original := ordinary a away
    omega
  have atBad : degree S (C.port bad) ≤ 5 := by
    have balance := count bad
    omega
  have relation := SingleDefectDiskChords.boundary_adj_at S C simple lower bad upper atBad i j
  dsimp only [S,C] at relation
  simpa only [EulerianSimpleColouring.primal,PuncturedStarGeometry.cap_port,
    SimpleGraph.induce_adj] using relation

include cyclic arity tri sphere low in
theorem supplied
    (ordinary : ∀ a : Fin (n + 5), a ≠ 0 →
      G.degree (PuncturedStarReturns.rim rotation d (n := n) a) = 5)
    (tip : G.degree (PuncturedStarReturns.rim rotation d (n := n) 0) ≤ 6)
    (i j : Fin (n + 5)) :
    G.Adj (PuncturedStarReturns.rim rotation d i) (PuncturedStarReturns.rim rotation d j) ↔
      (cycleGraph (n + 5)).Adj i j :=
  supplied_at rotation d cyclic arity tri sphere low 0 ordinary tip i j

end
end FourColor.SingleSixRimGeometry
