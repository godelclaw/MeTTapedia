import Mettapedia.GraphTheory.FourColor.ShoreInnerFaceTransport
import Mettapedia.GraphTheory.FourColor.PlanePatchCurvature

/-! # The actual native port boundary supplies a plane patch

Reroot the literal retained rotation at its selected port face. Its outer
facial darts are exactly the supplied simple boundary cycle, and every
cut port is based on that face. The source Euler equation and cyclic
stars are retained by the edge restriction.
-/

namespace Mettapedia.GraphTheory.FourColor.NativeShorePlanePatch

open _root_.SimpleGraph SimpleGraphDartRotation InducedShoreRotation
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24RotationCutDartDecomposition GoertzelV24RetainedRegionBoundaryOrder
open GoertzelV24OrbitFaceWalk GoertzelV24TwoEdgeCutMinimality
open L0NativeMinimumPerimeter PlanePatchCurvature

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    (data : Data G) (side : Set V)

local instance graphEdges : Fintype G.edgeSet := G.fintypeEdgeSet

/-- The original literal map with only its outer flag placed on the
actual port-bearing face. Reversal and rotation are unchanged. -/
abbrev patchMap (boundary : BoundaryCycle data side) :=
  literal data side ((dartEquiv data side).symm boundary.root)

theorem mem_outer_iff (boundary : BoundaryCycle data side) (d : LiteralDart data side) :
    d ∈ outerDarts (patchMap data side boundary) ↔ dartEquiv data side d ∈ boundary.walk.darts := by
  rw [boundary.darts, mem_faceOrbitDarts_iff]
  change d ∈ orbitFaceDarts (patchMap data side boundary)
      (dartOrbitFace (patchMap data side boundary) (patchMap data side boundary).outer) ↔ _
  rw [mem_orbitFaceDarts_iff]
  have transport := RotationSystemExactTransport.sameFace_iff
    (literal data side boundary.outer) (inducedData data side boundary.outer).toRotationSystem
    (dartEquiv data side) (dart_alpha data side boundary.outer) (dart_rho data side boundary.outer)
    d ((dartEquiv data side).symm boundary.root)
  constructor
  · intro same
    apply Quotient.sound
    exact transport.mp (Quotient.exact same)
  · intro same
    apply Quotient.sound
    exact transport.mpr (Quotient.exact same)

/-- Simplicity is a statement about the original ordered facial
incidences, derived from the actual boundary cycle. -/
theorem outer_simple (boundary : BoundaryCycle data side) :
    Set.InjOn (patchMap data side boundary).vertOf (outerDarts (patchMap data side boundary)) := by
  have nodup : (boundary.walk.darts.map (fun d => d.fst)).Nodup := by
    rw [SimpleGraph.Walk.map_fst_darts]
    exact boundary.cycle.nodup_dropLast_support
  intro d hd e he equal
  apply (dartEquiv data side).injective
  apply List.inj_on_of_nodup_map nodup
    ((mem_outer_iff data side boundary d).mp hd)
    ((mem_outer_iff data side boundary e).mp he)
  apply Subtype.ext
  exact congrArg
    (fun v : EdgeShoreRotation.Vertex data.toRotationSystem (keep side) => v.val) equal

/-- Every original port vertex lies on this very outer face. -/
theorem port_vertex_on_outer (boundary : BoundaryCycle data side)
    (port : BoundaryDart data.toRotationSystem (· ∈ side)) :
    ∃ v ∈ boundaryVertices (patchMap data side boundary), v.val = port.val.val.fst := by
  obtain ⟨d, member, vertex⟩ := boundary.ports port
  let back := (dartEquiv data side).symm d
  refine ⟨(patchMap data side boundary).vertOf back, ?_, ?_⟩
  · apply Finset.mem_image.mpr
    exact ⟨back, (mem_outer_iff data side boundary back).mpr (by simpa only [back, Equiv.apply_symm_apply] using member), rfl⟩
  · exact vertex

def exitingAt (v : V) : Finset G.Dart :=
  (data.toRotationSystem.dartsAt v).filter fun d => d.snd ∉ side

theorem exiting_mem (v : V) (d : G.Dart) :
    d ∈ exitingAt data side v ↔ d.fst = v ∧ d.snd ∉ side := by
  simp [exitingAt, RotationSystem.dartsAt]

/-- Distinct actual port vertices bound the lost degree by one. -/
theorem exiting_at_most_one
    (unique : Function.Injective
      (fun p : BoundaryDart data.toRotationSystem (· ∈ side) => p.val.val.fst))
    (v : V) (inside : v ∈ side) :
    (exitingAt data side v).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro d hd e he
  obtain ⟨hd, outsideD⟩ := (exiting_mem data side v d).mp hd
  obtain ⟨he, outsideE⟩ := (exiting_mem data side v e).mp he
  let p : BoundaryDart data.toRotationSystem (· ∈ side) :=
    ⟨⟨d, by change d.fst ∈ side; exact hd.symm ▸ inside⟩, outsideD⟩
  let q : BoundaryDart data.toRotationSystem (· ∈ side) :=
    ⟨⟨e, by change e.fst ∈ side; exact he.symm ▸ inside⟩, outsideE⟩
  exact congrArg (fun a : BoundaryDart data.toRotationSystem (· ∈ side) => a.val.val)
    (unique (a₁ := p) (a₂ := q) (hd.trans he.symm))

theorem kept_filter (v : V) (inside : v ∈ side) :
    ((data.toRotationSystem.dartsAt v).filter
      fun d => data.toRotationSystem.edgeOf d ∈ keep side) =
    ((data.toRotationSystem.dartsAt v).filter fun d => d.snd ∈ side) := by
  ext d
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨based, retained⟩
    exact ⟨based, ((mem_keep_dart side d).mp retained).2⟩
  · rintro ⟨based, second⟩
    have first : d.fst = v := by
      have h := (Finset.mem_filter.mp based).2
      exact h
    exact ⟨based, (mem_keep_dart side d).mpr ⟨first.symm ▸ inside, second⟩⟩

theorem retained_vertex_inside
    (v : EdgeShoreRotation.Vertex data.toRotationSystem (keep side)) : v.val ∈ side := by
  obtain ⟨d, based, retained⟩ := PhysicalForkCodeCut.mem_touched.mp v.property
  exact based ▸ ((mem_keep_dart side d).mp retained).1

/-- Degree is retained plus lost actual incidences at the same vertex. -/
theorem degree_balance (boundary : BoundaryCycle data side)
    (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)
    (v : EdgeShoreRotation.Vertex data.toRotationSystem (keep side)) :
    ((patchMap data side boundary).dartsAt v).card + (exitingAt data side v.val).card = 3 := by
  have partition := Finset.card_filter_add_card_filter_not
    (s := data.toRotationSystem.dartsAt v.val) (fun d => d.snd ∈ side)
  rw [← kept_filter data side v.val (retained_vertex_inside data side v)] at partition
  rw [← EdgeShoreRotation.degree_eq ((dartEquiv data side).symm boundary.root) v] at partition
  exact partition.trans (sphere.spherical.cubic v.val)

theorem degree_cases (boundary : BoundaryCycle data side)
    (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)
    (unique : Function.Injective
      (fun p : BoundaryDart data.toRotationSystem (· ∈ side) => p.val.val.fst))
    (v : EdgeShoreRotation.Vertex data.toRotationSystem (keep side)) :
    ((patchMap data side boundary).dartsAt v).card = 2 ∨
      ((patchMap data side boundary).dartsAt v).card = 3 := by
  have balance := degree_balance data side boundary sphere v
  have lost := exiting_at_most_one data side unique v.val
    (retained_vertex_inside data side v)
  omega

/-- A vertex away from the actual outer boundary loses no incidence. -/
theorem interior_degree (boundary : BoundaryCycle data side)
    (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)
    (v : EdgeShoreRotation.Vertex data.toRotationSystem (keep side))
    (interior : v ∉ boundaryVertices (patchMap data side boundary)) :
    ((patchMap data side boundary).dartsAt v).card = 3 := by
  have lost : (exitingAt data side v.val).card = 0 := by
    by_contra notZero
    obtain ⟨d, member⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero notZero)
    obtain ⟨based, outside⟩ := (exiting_mem data side v.val d).mp member
    let port : BoundaryDart data.toRotationSystem (· ∈ side) :=
      ⟨⟨d, by change d.fst ∈ side
              exact based.symm ▸ retained_vertex_inside data side v⟩, outside⟩
    obtain ⟨w, onOuter, original⟩ := port_vertex_on_outer data side boundary port
    have same : w = v := Subtype.ext (original.trans based)
    exact interior (same ▸ onOuter)
  have balance := degree_balance data side boundary sphere v
  omega

/-- Source connectedness, cyclic stars and Euler supply the plane patch.
Its boundary degrees and simple actual contour are proved above. -/
theorem patch (boundary : BoundaryCycle data side)
    (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)
    (connected : (G.induce side).Connected)
    (unique : Function.Injective
      (fun p : BoundaryDart data.toRotationSystem (· ∈ side) => p.val.val.fst)) :
    Patch (patchMap data side boundary) where
  connected := EdgeShoreRotation.connected _ (shore_connected data side connected)
  rotationCyclic := EdgeShoreRotation.rotationCyclic _ sphere.vertexRotationCyclic
  euler := EdgeShoreRotation.euler _ sphere.spherical sphere.primalConnected
    sphere.vertexRotationCyclic (shore_connected data side connected)
  outer_simple := outer_simple data side boundary
  boundary_degree := fun v _ => degree_cases data side boundary sphere unique v
  interior_degree := fun v off => interior_degree data side boundary sphere v off

/-- The minimum-cut matching argument supplies the distinct port bases
used above on this same actual source. -/
theorem cut_port_unique
    (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)
    (cut : SmallCyclicEdgeCut G)
    (minimum : ∀ other : SmallCyclicEdgeCut G, cut.edgeCut.card ≤ other.edgeCut.card) :
    Function.Injective (fun p : BoundaryDart data.toRotationSystem cut.side => p.val.val.fst) := by
  intro p q based
  let ep : G.edgeSet := ⟨p.val.val.edge, p.val.val.edge_mem⟩
  let eq : G.edgeSet := ⟨q.val.val.edge, q.val.val.edge_mem⟩
  have inCut (b : BoundaryDart data.toRotationSystem cut.side) :
      (⟨b.val.val.edge, b.val.val.edge_mem⟩ : G.edgeSet) ∈ cut.edgeCut := by
    apply (cut.hcut_eq _).mpr
    exact ⟨b.val.val.fst, b.val.val.snd,
      Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _,
      b.val.property, b.property⟩
  have incidentP : ep ∈ incidentEdgeFinset G p.val.val.fst := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Sym2.mem_mk_left _ _⟩
  have incidentQ : eq ∈ incidentEdgeFinset G p.val.val.fst := by
    have own : eq ∈ incidentEdgeFinset G q.val.val.fst := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Sym2.mem_mk_left _ _⟩
    exact (congrArg (fun v : V => eq ∈ incidentEdgeFinset G v) based).mpr own
  have cubic :=
    GoertzelV24SimpleGraphTaitBridge.incidentEdgeFinset_card_eq_three_of_toRotationSystem_isCubic
      data sphere.spherical.cubic
  have edges := CyclicMinimumMatching.endpoint_unique cubic cut minimum p.val.val.fst
    (inCut p) (inCut q) incidentP incidentQ
  have same : p.val.val.edge = q.val.val.edge :=
    congrArg (fun e : G.edgeSet => e.val) edges
  rcases (SimpleGraph.dart_edge_eq_iff _ _).mp same with forward | reverse
  · exact Subtype.ext (Subtype.ext forward)
  · have swapped : p.val.val.fst = q.val.val.snd :=
      congrArg (fun d : G.Dart => d.fst) reverse
    have forbidden : cut.side q.val.val.snd := by
      rw [← swapped]
      exact p.val.property
    exact False.elim (q.property forbidden)

/-- Every inner face of the rerooted actual patch has its original
pentagonal or hexagonal period. Its outer flag is the supplied port face. -/
theorem inner_periods (boundary : BoundaryCycle data side)
    (periods : ShoreInnerFaceTransport.InnerPentaHex data side boundary) :
    ∀ face ∈ innerFaces (patchMap data side boundary),
      (orbitFaceDarts (patchMap data side boundary) face).card = 5 ∨
        (orbitFaceDarts (patchMap data side boundary) face).card = 6 := by
  letI : DecidableEq (OrbitFace (patchMap data side boundary)) :=
    orbitFaceDecidableEq (patchMap data side boundary)
  intro face inner
  obtain ⟨d, rfl⟩ := exists_dartOrbitFace_eq (patchMap data side boundary) face
  have different : dartOrbitFace (inducedData data side boundary.outer).toRotationSystem
      (dartEquiv data side d) ≠
        dartOrbitFace (inducedData data side boundary.outer).toRotationSystem boundary.root := by
    intro equal
    have same := (RotationSystemExactTransport.sameFace_iff
      (literal data side boundary.outer) (inducedData data side boundary.outer).toRotationSystem
      (dartEquiv data side) (dart_alpha data side boundary.outer) (dart_rho data side boundary.outer)
      d ((dartEquiv data side).symm boundary.root)).mpr (Quotient.exact equal)
    exact (Finset.mem_erase.mp inner).1 (Quotient.sound same)
  have exactPeriod := periods (dartEquiv data side d) different
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
  have transport := RotationSystemExactTransport.faceOrbit_card
    (literal data side boundary.outer) (inducedData data side boundary.outer).toRotationSystem
    (dartEquiv data side) (dart_alpha data side boundary.outer) (dart_rho data side boundary.outer) d
  change ((literal data side boundary.outer).faceOrbit d).card = 5 ∨
    ((literal data side boundary.outer).faceOrbit d).card = 6
  rw [transport]
  exact exactPeriod

/-- The port vertex carries its original label exactly. Membership in the
retained carrier is supplied by the actual port-bearing cycle. -/
def portVertex (boundary : BoundaryCycle data side)
    (port : BoundaryDart data.toRotationSystem (· ∈ side)) :
    EdgeShoreRotation.Vertex data.toRotationSystem (keep side) :=
  ⟨port.val.val.fst, by
    obtain ⟨v, _onOuter, original⟩ := port_vertex_on_outer data side boundary port
    exact original ▸ v.property⟩

theorem portVertex_degree_two (boundary : BoundaryCycle data side)
    (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)
    (unique : Function.Injective
      (fun p : BoundaryDart data.toRotationSystem (· ∈ side) => p.val.val.fst))
    (port : BoundaryDart data.toRotationSystem (· ∈ side)) :
    ((patchMap data side boundary).dartsAt (portVertex data side boundary port)).card = 2 := by
  have member : port.val.val ∈ exitingAt data side (portVertex data side boundary port).val :=
    (exiting_mem data side _ _).mpr ⟨rfl, port.property⟩
  have positive := Finset.card_pos.mpr ⟨port.val.val, member⟩
  have upper := exiting_at_most_one data side unique (portVertex data side boundary port).val
    port.val.property
  have balance := degree_balance data side boundary sphere (portVertex data side boundary port)
  omega

/-- Ports correspond bijectively to the actual degree-two vertices.
Neither a boundary degree count nor its equality with cut width is assumed. -/
def portsEquivDegreeTwo (boundary : BoundaryCycle data side)
    (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)
    (unique : Function.Injective
      (fun p : BoundaryDart data.toRotationSystem (· ∈ side) => p.val.val.fst)) :
    BoundaryDart data.toRotationSystem (· ∈ side) ≃
      {v // v ∈ degreeTwo (patchMap data side boundary)} := by
  let map : BoundaryDart data.toRotationSystem (· ∈ side) →
      {v // v ∈ degreeTwo (patchMap data side boundary)} := fun port =>
    ⟨portVertex data side boundary port,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, portVertex_degree_two data side boundary sphere unique port⟩⟩
  apply Equiv.ofBijective map
  constructor
  · intro p q equal
    apply unique
    exact congrArg (fun v : {v // v ∈ degreeTwo (patchMap data side boundary)} => v.val.val) equal
  · intro v
    have two : ((patchMap data side boundary).dartsAt v.val).card = 2 :=
      (Finset.mem_filter.mp v.property).2
    have balance := degree_balance data side boundary sphere v.val
    have positive : 0 < (exitingAt data side v.val.val).card := by omega
    obtain ⟨d, member⟩ := Finset.card_pos.mp positive
    obtain ⟨based, outside⟩ := (exiting_mem data side v.val.val d).mp member
    let port : BoundaryDart data.toRotationSystem (· ∈ side) :=
      ⟨⟨d, by change d.fst ∈ side
              exact based.symm ▸ retained_vertex_inside data side v.val⟩, outside⟩
    refine ⟨port, Subtype.ext (Subtype.ext ?_)⟩
    exact based

theorem degreeTwo_card (boundary : BoundaryCycle data side)
    (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)
    (unique : Function.Injective
      (fun p : BoundaryDart data.toRotationSystem (· ∈ side) => p.val.val.fst)) :
    (degreeTwo (patchMap data side boundary)).card =
      Fintype.card (BoundaryDart data.toRotationSystem (· ∈ side)) := by
  have count := Fintype.card_congr (portsEquivDegreeTwo data side boundary sphere unique)
  simpa only [Fintype.card_coe] using count.symm

/-- This same source's oriented ports count exactly its actual cut edges. -/
theorem cut_ports_card (cut : SmallCyclicEdgeCut G) :
    Fintype.card (BoundaryDart data.toRotationSystem cut.side) = cut.edgeCut.card := by
  have count := GoertzelV24DeletedRegionBoundaryOrder.card_boundaryDart_deletedRegionKeep
    data.toRotationSystem (CyclicCutFaceBudget.deleted cut.compl)
  rw [CyclicCutFaceBudget.crossing_eq data cut.compl] at count
  have kept : GoertzelV24DeletedRegionRotationSplice.deletedRegionKeep
      (CyclicCutFaceBudget.deleted cut.compl) = cut.side := by
    funext v
    apply propext
    simp [GoertzelV24DeletedRegionRotationSplice.deletedRegionKeep,
      CyclicCutFaceBudget.deleted, SmallCyclicEdgeCut.compl]
  rw [kept] at count
  exact count

section Native

open GoertzelV24OpenTangleComposition GoertzelV24PortTangleGluing
open L0SewnCircuitCount L0ShoreBoundary GoertzelV24CyclicExactCutConnectedSides
open GoertzelV24RotationSystemPrimalGraphBacking L0NativeMinimumFaceCycles

variable {W I : Type} [Fintype W] [Fintype I] [DecidableEq W] [DecidableEq I]
    (O : OpenTangleData W I (Fin 6))

local instance sourceAdj : DecidableRel (rotationPrimalGraph (source O)).Adj := Classical.decRel _
local instance sourceEdges : Fintype (rotationPrimalGraph (source O)).edgeSet :=
  (rotationPrimalGraph (source O)).fintypeEdgeSet

/-- Both shores of the same native minimum supply actual plane patches,
with original pentagonal/hexagonal inner periods and exactly one
degree-two vertex per cut edge. Their actual boundary-length budget and
shorter-shore alternative are retained together. -/
theorem native_minimum_patches_of_minimum
    (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (sphere : BridgelessSphericalCubicMapData (source O))
    (simple : Function.Injective (source O).endpoints)
    (periods : ∀ d, ((source O).faceOrbit d).card = 5 ∨ ((source O).faceOrbit d).card = 6)
    (cut : SmallCyclicEdgeCut (rotationPrimalGraph (source O)))
    (minimum : ∀ other : SmallCyclicEdgeCut (rotationPrimalGraph (source O)),
      cut.edgeCut.card ≤ other.edgeCut.card) :
      (cut.edgeCut.card = 3 ∨ cut.edgeCut.card = 4) ∧
      ∃ left : BoundaryCycle (sourceData O simple) {v | cut.side v},
        ∃ right : BoundaryCycle (sourceData O simple) {v | ¬ cut.side v},
          Patch (patchMap (sourceData O simple) _ left) ∧
          Patch (patchMap (sourceData O simple) _ right) ∧
          ShoreInnerFaceTransport.InnerPentaHex (sourceData O simple) _ left ∧
          ShoreInnerFaceTransport.InnerPentaHex (sourceData O simple) _ right ∧
          (degreeTwo (patchMap (sourceData O simple) _ left)).card = cut.edgeCut.card ∧
          (degreeTwo (patchMap (sourceData O simple) _ right)).card = cut.edgeCut.card ∧
          left.walk.length + right.walk.length ≤ 4 * cut.edgeCut.card ∧
          (left.walk.length ≤ 2 * cut.edgeCut.card ∨ right.walk.length ≤ 2 * cut.edgeCut.card) := by
  obtain ⟨size, left, right, comparison, excess, short, leftPeriods, rightPeriods⟩ :=
    ShoreInnerFaceTransport.native_minimum_inner_faces_of_minimum O three sphere simple periods cut minimum
  let data := sourceData O simple
  have backed : BridgelessSphericalCubicMapData data.toRotationSystem :=
    RotationSystemExactTransport.mapClass (source O) data.toRotationSystem
      (primalDartEquiv (source O) simple) (Equiv.refl (W ⊕ Fin 4))
      (primalDartEquiv_alpha (source O) simple) (fun _ => rfl)
      (primalDartEquiv_rho (source O) simple) sphere
  have lower : CyclicEdgeConnectivityAtLeast (rotationPrimalGraph (source O)) cut.edgeCut.card := minimum
  have shores := induce_both_sides_connected_of_card_eq sphere.primalConnected lower cut rfl
  have uniqueLeft := cut_port_unique data backed cut minimum
  have uniqueRight := cut_port_unique data backed cut.compl minimum
  have leftCount : (degreeTwo (patchMap data _ left)).card = cut.edgeCut.card :=
    (degreeTwo_card data _ left backed uniqueLeft).trans
      ((Fintype.card_congr (Equiv.refl _)).trans (cut_ports_card data cut))
  have rightCount : (degreeTwo (patchMap data _ right)).card = cut.edgeCut.card :=
    (degreeTwo_card data _ right backed uniqueRight).trans
      ((Fintype.card_congr (Equiv.refl _)).trans (cut_ports_card data cut.compl))
  exact ⟨size, left, right,
    patch data _ left backed shores.1 uniqueLeft,
    patch data _ right backed shores.2 uniqueRight,
    leftPeriods, rightPeriods, leftCount, rightCount, comparison.trans excess, short⟩

/-- An arbitrary given cut supplies an edge-cardinality minimum; the
same-cut geometric theorem then retains all its observations. -/
theorem native_minimum_patches
    (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (sphere : BridgelessSphericalCubicMapData (source O))
    (simple : Function.Injective (source O).endpoints)
    (periods : ∀ d, ((source O).faceOrbit d).card = 5 ∨ ((source O).faceOrbit d).card = 6)
    (given : SmallCyclicEdgeCut (rotationPrimalGraph (source O))) :
    ∃ cut : SmallCyclicEdgeCut (rotationPrimalGraph (source O)),
      (∀ other : SmallCyclicEdgeCut (rotationPrimalGraph (source O)),
        cut.edgeCut.card ≤ other.edgeCut.card) ∧
      (cut.edgeCut.card = 3 ∨ cut.edgeCut.card = 4) ∧
      ∃ left : BoundaryCycle (sourceData O simple) {v | cut.side v},
        ∃ right : BoundaryCycle (sourceData O simple) {v | ¬ cut.side v},
          Patch (patchMap (sourceData O simple) _ left) ∧
          Patch (patchMap (sourceData O simple) _ right) ∧
          ShoreInnerFaceTransport.InnerPentaHex (sourceData O simple) _ left ∧
          ShoreInnerFaceTransport.InnerPentaHex (sourceData O simple) _ right ∧
          (degreeTwo (patchMap (sourceData O simple) _ left)).card = cut.edgeCut.card ∧
          (degreeTwo (patchMap (sourceData O simple) _ right)).card = cut.edgeCut.card ∧
          left.walk.length + right.walk.length ≤ 4 * cut.edgeCut.card ∧
          (left.walk.length ≤ 2 * cut.edgeCut.card ∨ right.walk.length ≤ 2 * cut.edgeCut.card) := by
  obtain ⟨cut, minimum, _⟩ :=
    L0NativeCyclicCutLowerBound.minimum_cut_geometry O three sphere simple given
  exact ⟨cut, minimum, native_minimum_patches_of_minimum O three sphere simple periods cut minimum⟩

end Native

end
end Mettapedia.GraphTheory.FourColor.NativeShorePlanePatch
