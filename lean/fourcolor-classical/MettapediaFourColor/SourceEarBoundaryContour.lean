import MettapediaFourColor.SourceEarFaceShores
import MettapediaFourColor.SourceBoundaryContour

/-!
# Saturated joint source ears supply one actual alternating contour

The native source interpretation supplies both connected facial shores
and unique exits. Their frontier is consequently one simple original
graph cycle, of length twice the ear count. Every edge alternates between
an original selected ear and the old core. Neither a contour nor a
successful colouring is an input.
-/
namespace FourColor.SourceEarBoundaryContour

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24CubicSmallBoundaryCycle EulerianSphere NativeThreeFringeSupply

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
  (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
  (q : X → V) (A : OriginalLowOddAncestry.Data G R core)
  (readback : ∀ v, v ≠ core → q (A.vertex v) = v)
  (F : NativeEarBatch.Form R (threes R core))
  (geometry : Geometry R) (simple : NativeSimpleCore.Simple R)
  (onto : Function.Surjective q) (observed : G.map q = rotationPrimalGraph R)
  (single : SourceConnectedFibres.SingleCore q core)
  (fibres : SourceConnectedFibres.Connected G q)
  (near : ∀ v ∈ threes R core, (rotationPrimalGraph R).Adj core v)
  (independent : ∀ u ∈ threes R core, ∀ v ∈ threes R core,
    ¬ (rotationPrimalGraph R).Adj u v)
  (full : (NativeCoreParity.oddOutside R core).card = 12)
  (coreDegree : degree R core = 2 * (threes R core).card + 6)

local notation "kept" => SourceJointEarColouring.core_kept R core
local notation "P" => SourceJointEarAbsorption.project R (threes R core) F core kept
local notation "c" => SourceJointEarAbsorption.marker R (threes R core) F core kept
local notation "side" => fun x : X => (P ∘ q) x = c
local notation "faces" => SourceRegionEuler.faces rotation side
local notation "H" => NativeTriangularDual.graph rotation sphere

include sphere originalDegrees degrees readback geometry simple onto observed single fibres
  near independent full coreDegree in
theorem for_form (positive : (threes R core).Nonempty) :
    ∃ v : X, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 2 * (threes R core).card ∧
      (∀ d : G.Dart, d.edge ∈ p.edges ↔
        d ∈ SourceFaceFrontier.exits rotation faces ∨
          d.symm ∈ SourceFaceFrontier.exits rotation faces) ∧
      (∀ d : G.Dart, d.edge ∈ p.edges →
        (q d.fst ∈ threes R core ∧ q d.snd = core) ∨
          (q d.fst = core ∧ q d.snd ∈ threes R core)) := by
  have unique := SourceEarBoundaryUnbranched.supplied rotation sphere originalDegrees R core
    degrees q A readback F geometry simple onto observed single fibres near independent
    full coreDegree
  have shores := SourceEarFaceShores.supplied rotation sphere originalDegrees R core
    degrees q A readback F geometry simple onto observed single fibres near independent
    full coreDegree positive
  have nonempty : (SourceFaceFrontier.exits rotation faces).Nonempty := by
    have count := SourceEarBoundaryNormal.exact_boundary rotation sphere originalDegrees R core
      degrees q A readback F geometry simple onto observed single fibres near independent
      full coreDegree
    have exits := SourceFaceFrontier.exits_card rotation sphere
      (NativeFiveSixDual.low originalDegrees) faces
    apply Finset.card_pos.mp
    have many := Finset.card_pos.mpr positive
    omega
  obtain ⟨v,p,cycle,complete⟩ := SourceBoundaryContour.supplied rotation sphere faces
    unique.1 unique.2.1 shores.1 shores.2 nonempty
  have length := SourceBoundaryCycles.length rotation faces p cycle.isTrail complete
  have count := SourceEarBoundaryNormal.exact_boundary rotation sphere originalDegrees R core
    degrees q A readback F geometry simple onto observed single fibres near independent
    full coreDegree
  have exits := SourceFaceFrontier.exits_card rotation sphere
    (NativeFiveSixDual.low originalDegrees) faces
  refine ⟨v,p,cycle,by omega,complete,?_⟩
  intro d member
  rcases (complete d).mp member with forward | reverse
  · exact SourceEarBoundaryNormal.cut_endpoints rotation sphere originalDegrees R core
      degrees q A readback F geometry simple onto observed single fibres near independent
      full coreDegree d forward
  · have endpoints := SourceEarBoundaryNormal.cut_endpoints rotation sphere originalDegrees R core
      degrees q A readback F geometry simple onto observed single fibres near independent
      full coreDegree d.symm reverse
    rcases endpoints with first | second
    · exact Or.inr ⟨first.2,first.1⟩
    · exact Or.inl ⟨second.2,second.1⟩

omit F near independent in
include sphere originalDegrees degrees readback geometry simple onto observed single fibres
  full coreDegree in
theorem supplied
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
      (rotationPrimalGraph R).Adj v w → degree R w = 6)
    (positive : (threes R core).Nonempty) :
    ∃ F : NativeEarBatch.Form R (threes R core), ∃ v : X, ∃ p : G.Walk v v,
      p.IsCycle ∧ p.length = 2 * (threes R core).card ∧
        (∀ d : G.Dart, d.edge ∈ p.edges ↔
          d ∈ SourceFaceFrontier.exits rotation
            (SourceRegionEuler.faces rotation
              (fun x => (SourceJointEarAbsorption.project R (threes R core) F core kept ∘ q) x =
                SourceJointEarAbsorption.marker R (threes R core) F core kept)) ∨
          d.symm ∈ SourceFaceFrontier.exits rotation
            (SourceRegionEuler.faces rotation
              (fun x => (SourceJointEarAbsorption.project R (threes R core) F core kept ∘ q) x =
                SourceJointEarAbsorption.marker R (threes R core) F core kept))) ∧
        (∀ d : G.Dart, d.edge ∈ p.edges →
          (q d.fst ∈ threes R core ∧ q d.snd = core) ∨
            (q d.fst = core ∧ q d.snd ∈ threes R core)) := by
  have three : ∀ v ∈ threes R core, degree R v = 3 := fun _ member =>
    (Finset.mem_filter.mp member).2.2
  have near : ∀ v ∈ threes R core, (rotationPrimalGraph R).Adj core v := by
    intro v member
    obtain ⟨away,atThree⟩ := (Finset.mem_filter.mp member).2
    by_contra absent
    have lower := remote v away absent
    omega
  have independent : ∀ u ∈ threes R core, ∀ v ∈ threes R core,
      ¬ (rotationPrimalGraph R).Adj u v := by
    intro u first v second edge
    obtain ⟨away,atThree⟩ := (Finset.mem_filter.mp first).2
    obtain ⟨otherAway,otherThree⟩ := (Finset.mem_filter.mp second).2
    have six := isolated u away atThree v otherAway edge
    omega
  obtain ⟨F⟩ := NativeEarBatch.supplied R (threes R core) geometry three independent
  exact ⟨F,for_form rotation sphere originalDegrees R core degrees q A readback F geometry
    simple onto observed single fibres near independent full coreDegree positive⟩

end
end FourColor.SourceEarBoundaryContour
