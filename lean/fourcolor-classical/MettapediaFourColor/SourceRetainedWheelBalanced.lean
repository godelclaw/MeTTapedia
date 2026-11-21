import MettapediaFourColor.SourceRetainedWheelColouring
import MettapediaFourColor.SourceBoundaryTightInterior
import MettapediaFourColor.SourceEarHingeBudget
import MettapediaFourColor.SourceWheelInteriorComponent
import MettapediaFourColor.SourceTightFivePentagonRegion
import MettapediaFourColor.SourceSmallCurvatureRegion

/-!
# Tight retained-wheel source branches reconstruct complete colourings

The actual nineteen-vertex footprint supplies thirteen strict interior
vertices in the four-ear case, and ten in the five-ear case. Equality
in the frontier curvature budget makes that interior tight and connected
unless the original source is already coloured. Peeling contradicts its
independent size bound. No smaller-map colouring premise is retained.
-/
namespace FourColor.SourceRetainedWheelBalanced

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply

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
  (originalDegrees : ∀ x, G.degree x = 5 ∨ G.degree x = 6)
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (remaining : NativeSimpleSaturatedFrontier.Residual R core)
  (q : X → V) (A : OriginalLowOddAncestry.Data G R core)
  (readback : ∀ v, v ≠ core → q (A.vertex v) = v)
  (onto : Function.Surjective q) (observed : G.map q = rotationPrimalGraph R)
  (single : SourceConnectedFibres.SingleCore q core)
  (fibres : SourceConnectedFibres.Connected G q)
  (large : 7 ≤ Nat.card {x // q x = core})
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
  (domain : WheelGeometricDomain.Data rotation) (d : G.Dart) (six : G.degree d.fst = 6)
  (profile : ∀ i : EvenWheelBoundaryReading.Index 1,
    G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6)
  (marked : ∀ x ∈ (CoreWheelEntry.occurrence rotation domain d six profile
    (by decide : Even 6)).cluster, q x = core)

local notation "m" => Finset.card (threes R core)
local notation "p" => Finset.card (SourceCollapsedRegionAccount.pentagons (G := G) q core)
local notation "side" => SourceEarCoreBoundary.region R core q
local notation "I" => SourceRegionFrontier.interior rotation side
local notation "P" => CoreWheelEntry.occurrence rotation domain d six profile (by decide : Even 6)

include sphere originalDegrees geometry remaining readback onto observed single fibres large
  remote odd marked in
theorem at_balance (paid : p + 2 * m ≤ 12) : G.Colorable 4 := by
  obtain ⟨positive,small,full,coreDegree⟩ :=
    NativeSimpleSaturatedFrontier.remaining_cases R core geometry odd remaining
  have near : ∀ v ∈ threes R core, (rotationPrimalGraph R).Adj core v := by
    intro v member
    obtain ⟨away,three⟩ := (Finset.mem_filter.mp member).2
    by_contra absent
    have lower := remote v away absent
    omega
  have three : ∀ v ∈ threes R core, degree R v = 3 :=
    fun _ member => (Finset.mem_filter.mp member).2.2
  have independent : ∀ u ∈ threes R core, ∀ v ∈ threes R core,
      ¬ (rotationPrimalGraph R).Adj u v := by
    intro u first v last edge
    have high := remaining.isolated u (Finset.mem_filter.mp first).2.1 (three u first)
      v (Finset.mem_filter.mp last).2.1 edge
    have low := three v last
    omega
  obtain ⟨F⟩ := NativeEarBatch.supplied R (threes R core) geometry three independent
  have many := SourceRetainedWheelInterior.geometric originalDegrees R core remaining.degrees q A
    readback remaining.simple observed single rotation sphere domain d six profile marked
  rcases SourceRetainedWheelCurvature.for_form rotation sphere originalDegrees R core geometry
      remaining q A readback onto observed single fibres large F near independent full coreDegree
      many with solved | budget
  · exact solved
  have cases : (m = 4 ∧ p = 4) ∨ (m = 5 ∧ p = 2) := by omega
  have lower := SourceEarHingeBudget.interior_lower rotation sphere originalDegrees R core
    remaining.degrees q A readback F geometry remaining.simple onto observed single fibres near
    independent full coreDegree (by omega) domain d six profile marked
  let project := SourceJointEarAbsorption.project R (threes R core) F core
    (SourceJointEarColouring.core_kept R core)
  let marker := SourceJointEarAbsorption.marker R (threes R core) F core
    (SourceJointEarColouring.core_kept R core)
  have simpleNew := SourceJointEarAbsorption.simple R (threes R core) F remaining.simple
  have ontoNew := (SourceJointEarAbsorption.onto R (threes R core) F core
    (SourceJointEarColouring.core_kept R core)).comp onto
  have graphNew := SourceJointEarAbsorption.source_graph R (threes R core) F core
    (SourceJointEarColouring.core_kept R core) geometry three near G q observed
  have fibresNew := SourceJointEarAbsorption.source_fibres R (threes R core) F core
    (SourceJointEarColouring.core_kept R core) near G q observed fibres
  have singleNew := SourceJointEarAbsorption.source_single R (threes R core) F core
    (SourceJointEarColouring.core_kept R core) q single
  have equal := SourceEarCoreBoundary.side_eq R core q F
  have shores := NativeSourceConnectedShore.both F.map F.geometry G (project ∘ q) graphNew ontoNew
    fibresNew marker
  rw [← equal] at shores
  have exteriorSide : (G.induce {x | ¬ side x}).Connected := by
    have same : {x | (project ∘ q) x ≠ marker} = {x | ¬ side x} := by
      ext x
      exact not_congr (congrFun equal x).symm.to_iff
    rw [← same]
    exact shores.2
  have coreNew := SourceJointEarAbsorption.core_degree R (threes R core) F core
    (SourceJointEarColouring.core_kept R core) near coreDegree
  change degree F.map marker = m+6 at coreNew
  have enough := SourceLowOddColouring.outside_card F.map marker (project ∘ q) simpleNew
    ontoNew singleNew
  have opposite : 7 ≤ Nat.card {x // ¬ side x} := by
    have same : (fun x => (project ∘ q) x ≠ marker) = fun x => ¬ side x := by rw [equal]
    rw [same] at enough
    omega
  have exactCount := SourceEarBoundaryNormal.exact_boundary rotation sphere originalDegrees
    R core remaining.degrees q A readback F geometry remaining.simple onto observed single fibres
    near independent full coreDegree
  have newPentagons :
      (SourceCollapsedRegionAccount.pentagons (G := G) (project ∘ q) marker).card = m :=
    exactCount.1
  have account := SourceCollapsedRegionAccount.account rotation sphere F.map marker F.geometry
    simpleNew (project ∘ q) ontoNew graphNew singleNew originalDegrees
  have tight : Nat.card (G.induce {x | side x}).edgeSet + (2*m+3) =
      3*Nat.card {x // side x} := by
    rw [← equal] at account
    change Nat.card (G.induce {x | side x}).edgeSet + degree F.map marker +
      (SourceCollapsedRegionAccount.pentagons (G := G) (project ∘ q) marker).card =
        3*Nat.card {x // side x} + 3 at account
    omega
  have boundary := (SourceEarBoundaryUnbranched.supplied rotation sphere originalDegrees
    R core remaining.degrees q A readback F geometry remaining.simple onto observed single fibres
    near independent full coreDegree).2.2
  rw [← equal] at boundary exactCount
  have edges := SourceRegionFrontier.boundary_edges rotation sphere side
  have exits := SourceFaceFrontier.exits_card rotation sphere
    (NativeFiveSixDual.low originalDegrees) (SourceRegionEuler.faces rotation side)
  have boundaryEdges : 2*m ≤ Nat.card
      (G.induce (SourceRegionFrontier.boundary rotation side : Set X)).edgeSet := by omega
  have closed : ∀ x, I x → ∀ y, G.Adj x y → side y := by
    intro x member y edge
    by_contra outside
    have atCore := SourceRetainedWheelCurvature.interior_core rotation sphere originalDegrees
      R core remaining q A readback observed single near independent x member
    have onBoundary := SourceEarHingeSupply.boundary_of_exterior rotation sphere originalDegrees
      R core remaining.degrees q A readback F geometry remaining.simple onto observed single
      fibres near independent full coreDegree (by omega) x y atCore edge outside
    exact member.2 (Finset.mem_filter.mp onBoundary).1
  have pentagonSubset : Finset.univ.filter (fun x => I x ∧ G.degree x = 5) ⊆
      SourceCollapsedRegionAccount.pentagons (G := G) q core := by
    intro x member
    obtain ⟨within,five⟩ := (Finset.mem_filter.mp member).2
    simp only [SourceCollapsedRegionAccount.pentagons,Finset.mem_filter,
      Finset.mem_univ,true_and]
    exact ⟨SourceRetainedWheelCurvature.interior_core rotation sphere originalDegrees R core
      remaining q A readback observed single near independent x within,five⟩
  have pentagonCount := Finset.card_le_card pentagonSubset
  rcases SourceBoundaryTightInterior.colourable_or_tight rotation sphere originalDegrees side
      shores.1 exteriorSide opposite m tight boundary boundaryEdges closed many (by omega)
      with solved | tightInterior
  · exact solved
  have exterior := SourceRegionFrontier.exterior_connected rotation sphere side exteriorSide
  have otherEnough : 7 ≤ Nat.card {x // ¬ I x} := by
    let embed : {x // ¬ side x} → {x // ¬ I x} := fun x =>
      ⟨x.val,fun member => x.property member.1⟩
    have injective : Function.Injective embed := by
      intro a b same
      exact Subtype.ext (congrArg (fun x : {x // ¬ I x} => x.val) same)
    exact opposite.trans (Nat.card_le_card_of_injective embed injective)
  have freeWithin : ∀ i, side ((P).free i) := by
    apply SourceRetainedWheelInterior.free_within originalDegrees R core remaining.degrees q A
      readback remaining.simple observed single P marked
    intro i
    obtain ⟨a,b,_,first,last,_,different,_,_,atA,atB,_⟩ :=
      CoreWheelEntry.triple rotation domain d six profile (by decide : Even 6) i
    exact ⟨a,b,different,first,last,marked a atA,marked b atB⟩
  have hub := SourceWheelInteriorComponent.hub_interior rotation sphere R core q P marked
  have component := SourceWheelInteriorComponent.component_count rotation sphere R core q P
    marked freeWithin rfl
  rcases SourceTightRegionComponent.colourable_or_connected G I (P).hub hub rotation sphere
      originalDegrees exterior otherEnough tightInterior component with solved | interiorConnected
  · exact solved
  rcases cases with four | five
  · rcases SourceTightFivePentagonRegion.colourable_or_bound rotation sphere originalDegrees I
        interiorConnected exterior otherEnough tightInterior (by omega) with solved | bound
    · exact solved
    · exact False.elim (by omega)
  · have bound := SourceSmallCurvatureRegion.bound rotation sphere originalDegrees I
      interiorConnected exterior otherEnough tightInterior (by omega)
    exact False.elim (by omega)

include sphere originalDegrees geometry remaining readback onto observed single fibres large
  remote odd marked in
theorem four_ears (four : m = 4) (few : p ≤ 4) : G.Colorable 4 :=
  at_balance rotation sphere originalDegrees R core geometry remaining q A readback onto observed
    single fibres large remote odd domain d six profile marked (by omega)

include sphere originalDegrees geometry remaining readback onto observed single fibres large
  remote odd marked in
theorem five_ears_at_most_two (five : m = 5) (few : p ≤ 2) : G.Colorable 4 :=
  at_balance rotation sphere originalDegrees R core geometry remaining q A readback onto observed
    single fibres large remote odd domain d six profile marked (by omega)

include sphere originalDegrees geometry remaining readback onto observed single fibres large
  remote odd marked in
theorem remaining_cases : G.Colorable 4 ∨ m = 5 ∧ 3 ≤ p ∧ p ≤ 5 := by
  rcases SourceRetainedWheelColouring.remaining_cases rotation sphere originalDegrees R core
      geometry remaining q A readback onto observed single fibres large remote odd domain d six
      profile marked with solved | cases
  · exact Or.inl solved
  by_cases paid : p + 2*m ≤ 12
  · exact Or.inl (at_balance rotation sphere originalDegrees R core geometry remaining q A readback
      onto observed single fibres large remote odd domain d six profile marked paid)
  · exact Or.inr (by omega)

end
end FourColor.SourceRetainedWheelBalanced
