import MettapediaFourColor.PuncturedStarGeometry

/-!
# Degree-three exterior vertices do not introduce chords in an all-five rim

Delete just the hub. Every retained vertex still has degree at least
two, and the all-five rim becomes an exact degree-four disk boundary.
The established actual boundary descent therefore supplies chordlessness
without a global degree-four minimum.
-/
namespace FourColor.FiveRimLowerThreeRim

open SimpleGraph Equiv Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
open GoertzelV24FaceDualConnectedness
open PuncturedStarReturns PuncturedStarGeometry

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) {n : ℕ}
  (cyclic : rotation.IsVertexwiseCyclic) (arity : G.degree d.fst = n + 5)
  (tri : Triangular rotation)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (lower : ∀ v, v ≠ d.fst → 3 ≤ G.degree v)
  (five : ∀ i : Fin (n + 5), G.degree (rim rotation d i) = 5)

include cyclic arity tri sphere lower five in
theorem supplied (i j : Fin (n + 5)) :
    G.Adj (rim rotation d i) (rim rotation d j) ↔ (cycleGraph (n + 5)).Adj i j := by
  have minimum (v : ↥(keep d)) : 2 ≤ (G.induce (keep d : Set V)).degree v := by
    have count := PuncturedStarGeometry.kept_degree d v
    have away : v.val ≠ d.fst := (Finset.mem_erase.mp v.property).1
    have high := lower v.val away
    split_ifs at count <;> omega
  let C : IndexedTriangularDisk.Cap
      (PuncturedStarReturns.data rotation d cyclic arity tri).toRotationSystem
        (DiskBoundaryChordExclusion.step (n + 2)) :=
    (PuncturedStarGeometry.reading rotation d cyclic arity tri).cap sphere minimum
  have port (k : Fin (n + 5)) : C.port k = ⟨rim rotation d k,retained rotation d k⟩ := rfl
  have four (k : Fin (n + 5)) : EulerianSphere.degree
      (PuncturedStarReturns.data rotation d cyclic arity tri).toRotationSystem (C.port k) = 4 := by
    rw [EulerianSimpleColouring.degree]
    have count := PuncturedStarGeometry.kept_degree d (C.port k)
    have near : G.Adj (C.port k).val d.fst :=
      (EvenWheelBoundaryReading.petal_adjacent rotation d k).symm
    rw [ite_eq_left near] at count
    have old := five k
    change G.degree (C.port k).val = 5 at old
    omega
  have relation := DiskBoundaryChordExclusion.boundary_adj
    (PuncturedStarReturns.data rotation d cyclic arity tri).toRotationSystem C
    (fun k => by rw [four]; decide) (fun k => by rw [four]) i j
  simpa only [EulerianSimpleColouring.primal,port,SimpleGraph.induce_adj] using relation

end
end FourColor.FiveRimLowerThreeRim
