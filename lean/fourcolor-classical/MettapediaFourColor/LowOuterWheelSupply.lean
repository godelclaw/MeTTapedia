import MettapediaFourColor.FiveRimLowOuterContinuation
import MettapediaFourColor.FiveRimLowerFourRim
import MettapediaFourColor.FiveRimAnnulusRecenter

/-!
# Geometry selects the hat parity through a low outer vertex

An all-five even hub fringe and one degree-four vertex at distance two
supply a literal outer annular occurrence. Recentring the actual hub dart
places that vertex at the selected position zero. Chordlessness and outer
injectivity follow from spherical geometry and the degree bounds, before
the strict colouring induction is used.
-/
namespace FourColor.LowOuterWheelSupply

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
open GoertzelV24FaceDualConnectedness
open PuncturedStarReturns (rim)
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (arity : G.degree d.fst = 2 * m + 6)
  (fringe : ∀ v, G.Adj d.fst v → G.degree v = 5)
  (lower : ∀ v, v ≠ d.fst → 4 ≤ G.degree v)
  (upper : ∀ v, v ≠ d.fst → G.degree v ≤ 6)
  (x : V) (four : G.degree x = 4)
  (outsideLower : ∀ v, v ≠ d.fst → v ≠ x → 5 ≤ G.degree v)
  (twoAway : ∃ v, G.Adj d.fst v ∧ G.Adj v x)

include sphere arity fringe four twoAway in
theorem outer_occurrence :
    let tri := EulerianDartGeometry.triangular rotation.toRotationSystem
      (EulerianSphere.ofSimple rotation sphere)
    ∃ j : Fin (2 * m + 6),
      FiveRimAnnulus.boundary rotation d sphere.cyclic arity tri j = x := by
  let tri := EulerianDartGeometry.triangular rotation.toRotationSystem
    (EulerianSphere.ofSimple rotation sphere)
  have five (i : Fin (2 * m + 6)) : G.degree (rim rotation d i) = 5 :=
    fringe _ (EvenWheelBoundaryReading.petal_adjacent rotation d i)
  have notHub : x ≠ d.fst := by
    intro same
    rw [same,arity] at four
    omega
  have notRim (i : Fin (2 * m + 6)) : x ≠ rim rotation d i := by
    intro same
    have old := five i
    rw [← same,four] at old
    omega
  obtain ⟨v,near,edge⟩ := twoAway
  obtain ⟨i,atRim⟩ := WheelNeighborhood.covers rotation d sphere.cyclic arity near
  change rim rotation d i = v at atRim
  have atX : G.Adj (rim rotation d i) x := by rwa [atRim]
  rcases FiveRimAnnulus.neighbours rotation d sphere.cyclic arity tri five i x atX with
    next | hub | previous | left | right
  · exact (notRim (i + 1) next).elim
  · exact (notHub hub).elim
  · exact (notRim (i - 1) previous).elim
  · exact ⟨i - 1,left.symm⟩
  · exact ⟨i,right.symm⟩

include sphere arity fringe lower upper four outsideLower twoAway in
theorem colourable (few : m ≤ 3)
    {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F) (parentSize : Nat.card G.Dart ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent) : G.Colorable 4 := by
  let tri := EulerianDartGeometry.triangular rotation.toRotationSystem
    (EulerianSphere.ofSimple rotation sphere)
  obtain ⟨j,atX⟩ := outer_occurrence rotation d sphere arity fringe x four twoAway
  let next := FiveRimAnnulusRecenter.root rotation d j
  have atHub : next.fst = d.fst := FiveRimAnnulusRecenter.at_hub rotation d j
  have nextArity : G.degree next.fst = 2 * m + 6 :=
    FiveRimAnnulusRecenter.root_arity rotation d arity j
  have nextFive (i : Fin (2 * m + 6)) : G.degree (rim rotation next i) = 5 := by
    apply fringe
    rw [← atHub]
    exact EvenWheelBoundaryReading.petal_adjacent rotation next i
  have nextLower (v : V) (away : v ≠ next.fst) : 4 ≤ G.degree v :=
    lower v (atHub ▸ away)
  have nextUpper (v : V) (away : v ≠ next.fst) : G.degree v ≤ 6 :=
    upper v (atHub ▸ away)
  have chordless (i k : Fin (2 * m + 6)) (edge : G.Adj (rim rotation next i)
      (rim rotation next k)) : k = i - 1 ∨ k = i + 1 := by
    have cycle := (FiveRimLowerFourRim.supplied rotation next sphere.cyclic nextArity tri
      sphere nextLower nextFive i k).mp edge
    have choices : i = k + 1 ∨ k = i + 1 := by
      simpa only [cycleGraph_adj,sub_eq_iff_eq_add,add_comm] using cycle
    exact choices.imp (fun same => eq_sub_iff_add_eq.mpr same.symm) id
  have zero : FiveRimAnnulus.boundary rotation next sphere.cyclic nextArity tri 0 = x :=
    (FiveRimAnnulusRecenter.boundary_zero rotation d sphere.cyclic arity tri j).trans atX
  have injective := FiveRimLowerFourAnnulus.boundary_injective rotation next sphere.cyclic
    nextArity tri nextFive chordless sphere nextLower nextUpper
  have ordinary (i : Fin (2 * m + 6)) (away : i ≠ 0) :
      5 ≤ G.degree (FiveRimAnnulus.boundary rotation next sphere.cyclic nextArity tri i) := by
    apply outsideLower
    · intro same
      exact FiveRimAnnulus.boundary_ne_hub rotation next sphere.cyclic nextArity tri nextFive i
        (same.trans atHub.symm)
    · intro same
      exact away (injective (same.trans zero.symm))
  have remaining (v : V) (away : v ≠ next.fst)
      (outside : v ≠ FiveRimAnnulus.boundary rotation next sphere.cyclic nextArity tri 0) :
      5 ≤ G.degree v := outsideLower v (atHub ▸ away) (zero ▸ outside)
  exact FiveRimLowOuterContinuation.colourable rotation next sphere.cyclic nextArity tri
    nextFive chordless sphere nextLower nextUpper (by rw [zero]; exact four) ordinary remaining few
      parent parentSize smaller

end
end FourColor.LowOuterWheelSupply
