import MettapediaFourColor.SourceEarHingeGeometry
import MettapediaFourColor.SourceLowOddSaturatedFrontier

/-!
# A remaining original-source obstruction has a leaf in its contracted core

The one-, two- and three-ear source cases are independently coloured.
The actual alternating frontier supplies a six-valent hinge in every
remaining case. In particular a source whose contracted induced core has
no leaf is already coloured. This is a geometric extension of the source
frontier, not closure of histories whose core does have a leaf.
-/
namespace FourColor.SourceLowOddHingeFrontier

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere NativeThreeFringeSupply

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X V E : Type} [Fintype X] [DecidableEq X]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph X} [DecidableRel G.Adj]
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (originalDegrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (R : RotationSystem.{0, 0, 0} V E) (core : V)
  (geometry : Geometry R)
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
  (remaining : NativeSimpleSaturatedFrontier.Residual R core)
  (q : X → V) (A : OriginalLowOddAncestry.Data G R core)
  (readback : ∀ v, v ≠ core → q (A.vertex v) = v)
  (onto : Function.Surjective q) (observed : G.map q = rotationPrimalGraph R)
  (single : SourceConnectedFibres.SingleCore q core)
  (fibres : SourceConnectedFibres.Connected G q)
  (large : 7 ≤ Nat.card {x // q x = core})

include sphere originalDegrees geometry remote odd remaining readback onto observed single fibres
  large in
theorem colourable_or_hinge : G.Colorable 4 ∨
    ∃ x, q x = core ∧ G.degree x = 6 ∧
      (SourceRegionFaceSupply.outsideDarts (G := G)
        (SourceEarCoreBoundary.region R core q) x).card = 3 ∧
      (∃ a ∈ SourceEarCoreBoundary.ears R core A,
        ∃ b ∈ SourceEarCoreBoundary.ears R core A,
        a ≠ b ∧ G.Adj x a ∧ G.Adj x b) ∧
      (∃! t, q t = core ∧ G.Adj x t) ∧
      (G.induce {y | q y = core ∧ y ≠ x}).Connected := by
  rcases SourceLowOddSaturatedFrontier.remaining_cases rotation sphere originalDegrees R core
      geometry remote odd remaining q A readback onto observed single fibres large with solved |
      ⟨cases,full,balance⟩
  · exact Or.inl solved
  have near : ∀ v ∈ threes R core, (rotationPrimalGraph R).Adj core v := by
    intro v member
    obtain ⟨away,three⟩ := (Finset.mem_filter.mp member).2
    by_contra absent
    have low := remote v away absent
    omega
  have independent : ∀ u ∈ threes R core, ∀ v ∈ threes R core,
      ¬ (rotationPrimalGraph R).Adj u v := by
    intro u first v second edge
    obtain ⟨away,three⟩ := (Finset.mem_filter.mp first).2
    obtain ⟨otherAway,otherThree⟩ := (Finset.mem_filter.mp second).2
    have six := remaining.isolated u away three v otherAway edge
    omega
  obtain ⟨F⟩ := NativeEarBatch.supplied R (threes R core) geometry
    (fun _ member => (Finset.mem_filter.mp member).2.2) independent
  exact Or.inr (SourceEarHingeGeometry.supplied_connected rotation sphere originalDegrees R core
    remaining.degrees q A readback F geometry remaining.simple onto observed single fibres near
    independent full balance (by omega) (by omega))

include sphere originalDegrees geometry remote odd remaining readback onto observed single fibres
  large in
theorem colourable_of_no_core_leaf
    (noLeaf : ∀ x, q x = core → ¬ ∃! t, q t = core ∧ G.Adj x t) :
    G.Colorable 4 := by
  rcases colourable_or_hinge rotation sphere originalDegrees R core geometry remote odd remaining
      q A readback onto observed single fibres large with solved | pending
  · exact solved
  · obtain ⟨x,within,_,_,_,unique,_⟩ := pending
    exact (noLeaf x within unique).elim

include sphere originalDegrees geometry remote odd remaining readback onto observed single fibres
  large in
theorem colourable_of_core_minimum_two
    (minimum : ∀ x, q x = core →
      2 ≤ ((G.neighborFinset x).filter (fun y => q y = core)).card) :
    G.Colorable 4 := by
  apply colourable_of_no_core_leaf rotation sphere originalDegrees R core geometry remote odd
    remaining q A readback onto observed single fibres large
  intro x within unique
  obtain ⟨t,member,only⟩ := unique
  have exactNeighbours : (G.neighborFinset x).filter (fun y => q y = core) = {t} := by
    ext y
    simp only [Finset.mem_filter,SimpleGraph.mem_neighborFinset,Finset.mem_singleton]
    constructor
    · rintro ⟨edge,inside⟩
      exact only y ⟨inside,edge⟩
    · rintro rfl
      exact ⟨member.2,member.1⟩
  have lower := minimum x within
  rw [exactNeighbours,Finset.card_singleton] at lower
  omega

end
end FourColor.SourceLowOddHingeFrontier
