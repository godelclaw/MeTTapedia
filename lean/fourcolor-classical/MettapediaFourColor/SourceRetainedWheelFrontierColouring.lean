import MettapediaFourColor.SourceRetainedWheelThreePentagons
import MettapediaFourColor.SourceFlatStarRegion
import MettapediaFourColor.SourceRegionEightBoundary
import MettapediaFourColor.SourceFlatStarBridgeColouring
import MettapediaFourColor.SourceBoundedFrontierColouring
import MettapediaFourColor.SourceTwelvePentagonColouring

/-!
# Exact frontier surplus supplies complete retained-wheel source colourings

Four absorbed pentagons close if one lies outside the strict interior,
or if the actual ten-vertex frontier has an additional edge. The remaining
four-pentagon interior has exactly four pentagons, exactly ten frontier
edges and edge deficit eleven. The exact account also bounds the surviving
five-pentagon frontiers without assuming their repair.
-/
namespace FourColor.SourceRetainedWheelFrontierColouring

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

abbrev interiorPentagons := (Finset.univ.filter (fun x => I x ∧ G.degree x = 5)).card
abbrev interiorEdges := Nat.card (G.induce {x | I x}).edgeSet
abbrev frontierEdges := Nat.card
  (G.induce (SourceRegionFrontier.boundary rotation side : Set X)).edgeSet

local notation "pI" => interiorPentagons rotation R core q
local notation "eI" => interiorEdges rotation R core q
local notation "nI" => Nat.card {x // I x}
local notation "eB" => frontierEdges rotation R core q

local macro "source_counts" : tactic => `(tactic|
  (dsimp only [interiorPentagons,interiorEdges,frontierEdges] at *; omega))

include sphere originalDegrees geometry remaining readback onto observed single fibres large
  remote odd marked in
theorem colourable_of_ten (five : m = 5) (few : pI ≤ 4)
    (budget : 3 * nI ≤ eI + 10) : G.Colorable 4 := by
  have frame := SourceRetainedWheelInteriorFrame.supplied rotation R core q sphere originalDegrees
    geometry remaining A readback onto observed single fibres large remote odd domain d six
    profile marked
  have many : 10 ≤ nI := by have bound := frame.lower; source_counts
  rcases SourceRegionComponentSlack.colourable_or_connected G I (P).hub frame.hub rotation sphere
      originalDegrees frame.outside frame.opposite (by source_counts) frame.component with
      solved | connected
  · exact solved
  rcases SourceConnectedExteriorDensity.colourable_or_bound rotation sphere originalDegrees I
      frame.outside (by source_counts) frame.opposite with solved | sparse
  · exact solved
  by_cases tight : eI + 9 = 3 * nI
  · exact SourceFlatStarRegion.at_nine rotation sphere originalDegrees I connected frame.outside
      frame.opposite (P).hub frame.hub frame.six frame.star_inside frame.star_six
      (by source_counts) tight (by source_counts)
  · exact SourceFlatStarRegion.at_ten rotation sphere originalDegrees I connected frame.outside
      frame.opposite (P).hub frame.hub frame.six frame.star_inside frame.star_six
      (by source_counts) (by source_counts) few

include sphere originalDegrees geometry remaining readback onto observed single fibres large
  remote odd marked in
theorem colourable_of_nine (five : m = 5) (few : pI ≤ 5)
    (budget : 3 * nI ≤ eI + 9) : G.Colorable 4 := by
  have frame := SourceRetainedWheelInteriorFrame.supplied rotation R core q sphere originalDegrees
    geometry remaining A readback onto observed single fibres large remote odd domain d six
    profile marked
  have many : 10 ≤ nI := by have bound := frame.lower; source_counts
  rcases SourceRegionComponentSlack.colourable_or_connected G I (P).hub frame.hub rotation sphere
      originalDegrees frame.outside frame.opposite (by source_counts) frame.component with
      solved | connected
  · exact solved
  rcases SourceConnectedExteriorDensity.colourable_or_bound rotation sphere originalDegrees I
      frame.outside (by source_counts) frame.opposite with solved | sparse
  · exact solved
  exact SourceFlatStarRegion.at_nine rotation sphere originalDegrees I connected frame.outside
    frame.opposite (P).hub frame.hub frame.six frame.star_inside frame.star_six
    (by source_counts) (by source_counts) few

include sphere originalDegrees geometry remaining readback onto observed single fibres large
  remote odd marked in
theorem four_pentagons_remaining (five : m = 5) (few : p ≤ 4) :
    G.Colorable 4 ∨ pI = 4 ∧ eB = 10 ∧ eI + 11 = 3 * nI := by
  have frame := SourceRetainedWheelInteriorFrame.supplied rotation R core q sphere originalDegrees
    geometry remaining A readback onto observed single fibres large remote odd domain d six
    profile marked
  have pentagons := frame.pentagons
  have account := frame.exact_budget
  have edges := frame.frontier_edges
  by_cases paid : 3 * nI ≤ eI + 10
  · exact Or.inl (colourable_of_ten rotation sphere originalDegrees R core geometry remaining q A
      readback onto observed single fibres large remote odd domain d six profile marked five
      (by source_counts) paid)
  · exact Or.inr (by source_counts)

include sphere originalDegrees geometry remaining readback onto observed single fibres large
  remote odd marked in
theorem four_with_extra_edge (five : m = 5) (few : p ≤ 4) (extra : 11 ≤ eB) :
    G.Colorable 4 := by
  rcases four_pentagons_remaining rotation sphere originalDegrees R core geometry remaining q A
      readback onto observed single fibres large remote odd domain d six profile marked five few
      with solved | exactCase
  · exact solved
  · exact False.elim (by source_counts)

include sphere originalDegrees geometry remaining readback onto observed single fibres large
  remote odd marked in
theorem four_with_boundary_pentagon (five : m = 5) (few : p ≤ 4) (missing : pI < p) :
    G.Colorable 4 := by
  rcases four_pentagons_remaining rotation sphere originalDegrees R core geometry remaining q A
      readback onto observed single fibres large remote odd domain d six profile marked five few
      with solved | exactCase
  · exact solved
  · exact False.elim (by source_counts)

include sphere originalDegrees geometry remaining readback onto observed single fibres large
  remote odd marked in
theorem remaining_cases : G.Colorable 4 ∨
    m = 5 ∧ 4 ≤ p ∧ p ≤ 5 ∧ 4 ≤ pI ∧ pI ≤ 5 ∧
      eI + 10 ≤ 3 * nI ∧ 3 * nI ≤ eI + pI + 7 ∧
      10 ≤ eB ∧ eB ≤ 12 ∧ 3 * nI + 3 + eB = eI + pI + 20 := by
  rcases SourceRetainedWheelThreePentagons.remaining_cases rotation sphere originalDegrees R core
      geometry remaining q A readback onto observed single fibres large remote odd domain d six
      profile marked with solved | cases
  · exact Or.inl solved
  have frame := SourceRetainedWheelInteriorFrame.supplied rotation R core q sphere originalDegrees
    geometry remaining A readback onto observed single fibres large remote odd domain d six
    profile marked
  have pentagons := frame.pentagons
  have account := frame.exact_budget
  have edges := frame.frontier_edges
  by_cases few : pI ≤ 3
  · exact Or.inl (colourable_of_ten rotation sphere originalDegrees R core geometry remaining q A
      readback onto observed single fibres large remote odd domain d six profile marked cases.1
      (by source_counts) (by source_counts))
  by_cases paid : 3 * nI ≤ eI + 9
  · exact Or.inl (colourable_of_nine rotation sphere originalDegrees R core geometry remaining q A
      readback onto observed single fibres large remote odd domain d six profile marked cases.1
      (by source_counts) paid)
  · exact Or.inr (by source_counts)

include sphere originalDegrees geometry remaining readback onto observed single fibres large
  remote odd marked in
theorem four_pentagon_geometry (five : m = 5) (few : p ≤ 4) : G.Colorable 4 ∨
    ((GoertzelV24CubicSmallBoundaryCycle.crossingEdgeFinset
        (NativeTriangularDual.graph rotation sphere)
        (fun f => f ∈ SourceRegionEuler.faces rotation I)).card = 8 ∧
      (GoertzelV24RotationVertexCutProfile.vertexSetRegionEdges
        (NativeTriangularDual.native rotation sphere)
        (SourceRegionEuler.faces rotation I)).card = eI) ∨
    ∃ edge : (G.induce {x | I x}).edgeSet, (G.induce {x | I x}).IsBridge edge.val := by
  rcases four_pentagons_remaining rotation sphere originalDegrees R core geometry remaining q A
      readback onto observed single fibres large remote odd domain d six profile marked five few
      with solved | exactCase
  · exact Or.inl solved
  have frame := SourceRetainedWheelInteriorFrame.supplied rotation R core q sphere originalDegrees
    geometry remaining A readback onto observed single fibres large remote odd domain d six
    profile marked
  have many : 10 ≤ nI := by have bound := frame.lower; source_counts
  rcases SourceRegionComponentSlack.colourable_or_connected G I (P).hub frame.hub rotation sphere
      originalDegrees frame.outside frame.opposite (by source_counts) frame.component with
      solved | connected
  · exact Or.inl solved
  exact Or.inr (SourceRegionEightBoundary.covered_or_bridge rotation sphere originalDegrees I
    connected frame.outside (by source_counts) frame.opposite exactCase.2.2)

include sphere originalDegrees geometry remaining readback onto observed single fibres large
  remote odd marked in
theorem four_pentagon_frontier (five : m = 5) (few : p ≤ 4) : G.Colorable 4 ∨
    (GoertzelV24CubicSmallBoundaryCycle.crossingEdgeFinset
      (NativeTriangularDual.graph rotation sphere)
      (fun f => f ∈ SourceRegionEuler.faces rotation I)).card = 8 ∧
    (GoertzelV24RotationVertexCutProfile.vertexSetRegionEdges
      (NativeTriangularDual.native rotation sphere)
      (SourceRegionEuler.faces rotation I)).card = eI := by
  rcases four_pentagons_remaining rotation sphere originalDegrees R core geometry remaining q A
      readback onto observed single fibres large remote odd domain d six profile marked five few
      with solved | exactCase
  · exact Or.inl solved
  have frame := SourceRetainedWheelInteriorFrame.supplied rotation R core q sphere originalDegrees
    geometry remaining A readback onto observed single fibres large remote odd domain d six
    profile marked
  have many : 10 ≤ nI := by have bound := frame.lower; source_counts
  rcases SourceRegionComponentSlack.colourable_or_connected G I (P).hub frame.hub rotation sphere
      originalDegrees frame.outside frame.opposite (by source_counts) frame.component with
      solved | connected
  · exact Or.inl solved
  rcases SourceRegionEightBoundary.covered_or_bridge rotation sphere originalDegrees I connected
      frame.outside (by source_counts) frame.opposite exactCase.2.2 with covered | ⟨edge,bridge⟩
  · exact Or.inr covered
  · exact Or.inl (SourceFlatStarBridgeColouring.colourable rotation sphere originalDegrees I many
      frame.opposite exactCase.2.2 (by source_counts) (P).hub frame.six frame.star_six connected
      frame.outside frame.hub frame.star_inside edge bridge)

include sphere originalDegrees geometry remaining readback onto observed single fibres large
  remote odd marked in
theorem four_with_large_interior (five : m = 5) (few : p ≤ 4) (many : 21 ≤ nI) :
    G.Colorable 4 := by
  rcases four_pentagons_remaining rotation sphere originalDegrees R core geometry remaining q A
      readback onto observed single fibres large remote odd domain d six profile marked five few
      with solved | exactCase
  · exact solved
  rcases four_pentagon_frontier rotation sphere originalDegrees R core geometry remaining q A
      readback onto observed single fibres large remote odd domain d six profile marked five few
      with solved | ⟨width,covered⟩
  · exact solved
  have frame := SourceRetainedWheelInteriorFrame.supplied rotation R core q sphere originalDegrees
    geometry remaining A readback onto observed single fibres large remote odd domain d six
    profile marked
  rcases SourceRegionComponentSlack.colourable_or_connected G I (P).hub frame.hub rotation sphere
      originalDegrees frame.outside frame.opposite (by source_counts) frame.component with
      solved | connected
  · exact solved
  exact SourceBoundedFrontierColouring.colourable rotation sphere originalDegrees I connected
    frame.outside 8 many frame.opposite exactCase.2.2
    (by source_counts) (by source_counts) width covered

include sphere originalDegrees geometry remaining readback onto observed single fibres large
  remote odd marked in
theorem four_pentagon_small_or_colour (five : m = 5) (few : p ≤ 4) :
    G.Colorable 4 ∨ nI ≤ 20 := by
  by_cases many : 21 ≤ nI
  · exact Or.inl (four_with_large_interior rotation sphere originalDegrees R core geometry
      remaining q A readback onto observed single fibres large remote odd domain d six profile
      marked five few many)
  · exact Or.inr (by omega)

include sphere originalDegrees geometry remaining readback onto observed single fibres large
  remote odd marked in
theorem colourable_of_ten_large (five : m = 5) (few : pI ≤ 5)
    (budget : 3 * nI ≤ eI + 10) (many : 20 ≤ nI) : G.Colorable 4 := by
  by_cases nine : 3 * nI ≤ eI + 9
  · exact colourable_of_nine rotation sphere originalDegrees R core geometry remaining q A
      readback onto observed single fibres large remote odd domain d six profile marked five few
      nine
  have tight : eI + 10 = 3 * nI := by omega
  have frame := SourceRetainedWheelInteriorFrame.supplied rotation R core q sphere originalDegrees
    geometry remaining A readback onto observed single fibres large remote odd domain d six
    profile marked
  rcases SourceRegionComponentSlack.colourable_or_connected G I (P).hub frame.hub rotation sphere
      originalDegrees frame.outside frame.opposite (by source_counts) frame.component with
      solved | connected
  · exact solved
  rcases SourceRegionSevenBoundary.colourable_or_count rotation sphere originalDegrees I connected
      frame.outside (by omega) frame.opposite tight with solved | ⟨width,covered⟩
  · exact solved
  exact SourceBoundedFrontierColouring.colourable rotation sphere originalDegrees I connected
    frame.outside 7 many frame.opposite tight few (by source_counts) width covered

include sphere originalDegrees geometry remaining readback onto observed single fibres large
  remote odd marked in
theorem five_with_extra_edges (five : m = 5) (few : p ≤ 5) (many : 20 ≤ nI)
    (extra : 12 ≤ eB) : G.Colorable 4 := by
  have frame := SourceRetainedWheelInteriorFrame.supplied rotation R core q sphere originalDegrees
    geometry remaining A readback onto observed single fibres large remote odd domain d six
    profile marked
  have pentagons : pI ≤ 5 := by have bound := frame.pentagons; source_counts
  have budget : 3 * nI ≤ eI + 10 := by have account := frame.exact_budget; source_counts
  exact colourable_of_ten_large rotation sphere originalDegrees R core geometry remaining q A
    readback onto observed single fibres large remote odd domain d six profile marked five
    pentagons budget many

include sphere originalDegrees geometry remaining readback onto observed single fibres large
  remote odd marked in
theorem five_with_large_interior (five : m = 5) (few : p ≤ 5) (many : 37 ≤ nI) :
    G.Colorable 4 := by
  have frame := SourceRetainedWheelInteriorFrame.supplied rotation R core q sphere originalDegrees
    geometry remaining A readback onto observed single fibres large remote odd domain d six
    profile marked
  have pentagons : pI ≤ 5 := by have bound := frame.pentagons; source_counts
  have budget : 3 * nI ≤ eI + 12 := by
    have account := frame.exact_budget
    have edges := frame.frontier_edges
    source_counts
  exact SourceTwelvePentagonColouring.colourable rotation sphere originalDegrees I frame.outside
    many frame.opposite budget pentagons

include sphere originalDegrees geometry remaining readback onto observed single fibres large
  remote odd marked in
theorem colourable_of_large_interior (many : 37 ≤ nI) : G.Colorable 4 := by
  rcases remaining_cases rotation sphere originalDegrees R core geometry remaining q A readback
      onto observed single fibres large remote odd domain d six profile marked with solved | cases
  · exact solved
  · exact five_with_large_interior rotation sphere originalDegrees R core geometry remaining q A
      readback onto observed single fibres large remote odd domain d six profile marked cases.1
      cases.2.2.1 many

include sphere originalDegrees geometry remaining readback onto observed single fibres large
  remote odd marked in
theorem small_or_colour : G.Colorable 4 ∨ nI ≤ 36 := by
  by_cases many : 37 ≤ nI
  · exact Or.inl (colourable_of_large_interior rotation sphere originalDegrees R core geometry
      remaining q A readback onto observed single fibres large remote odd domain d six profile
      marked many)
  · exact Or.inr (by omega)

end
end FourColor.SourceRetainedWheelFrontierColouring
