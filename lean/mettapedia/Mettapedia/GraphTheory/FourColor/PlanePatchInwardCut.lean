import Mettapedia.GraphTheory.FourColor.PatchInteriorDensity

/-! # Peeling a literal shore boundary in the original graph

Every old exit lies on the supplied outer cycle. Removing all its vertices
therefore exposes exactly the internal patch incidences crossing into that
cycle. The new cut preserves a genuine interior cycle and any cycle in the
original opposite shore, and strictly decreases the chosen shore's size.
-/

namespace Mettapedia.GraphTheory.FourColor.PlanePatchInwardCut

open _root_.SimpleGraph SimpleGraphDartRotation InducedShoreRotation
open GoertzelV24RotationCutDartDecomposition GoertzelV24OrbitFaceWalk
open GoertzelV24FaceOrbitIncidence
open PlanePatchCurvature L0NativeMinimumPerimeter NativeShoreGraphPatch

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    (data : Data G) (side : Set V) (boundary : BoundaryCycle data side)

local instance graphEdges : Fintype G.edgeSet := G.fintypeEdgeSet

def interiorSide (v : V) : Prop :=
  ∃ h : v ∈ side, (⟨v, h⟩ : side) ∉ boundaryVertices (patchData data side boundary).toRotationSystem

theorem interior_adj_stays {v w : V} (inner : interiorSide data side boundary v)
    (adj : G.Adj v w) : w ∈ side := by
  obtain ⟨inside, away⟩ := inner
  by_contra outside
  let port : BoundaryDart data.toRotationSystem (· ∈ side) :=
    ⟨⟨⟨(v, w), adj⟩, inside⟩, outside⟩
  exact away (port_base_mem_boundary data side boundary port)

def inwardPort
    (port : BoundaryDart data.toRotationSystem (interiorSide data side boundary)) :
    BoundaryDart (patchData data side boundary).toRotationSystem
      (fun v => v ∉ boundaryVertices (patchData data side boundary).toRotationSystem) := by
  let inside := port.val.property.choose
  have away := port.val.property.choose_spec
  have neighbor := interior_adj_stays data side boundary port.val.property port.val.val.adj
  exact ⟨⟨⟨(⟨port.val.val.fst, inside⟩, ⟨port.val.val.snd, neighbor⟩), port.val.val.adj⟩,
    away⟩, fun notBoundary => port.property ⟨neighbor, notBoundary⟩⟩

theorem inwardPort_injective : Function.Injective (inwardPort data side boundary) := by
  intro p q equal
  apply Subtype.ext
  apply Subtype.ext
  apply SimpleGraph.Dart.ext
  have original := congrArg (fun d : BoundaryDart (patchData data side boundary).toRotationSystem
    (fun v => v ∉ boundaryVertices (patchData data side boundary).toRotationSystem) =>
      (d.val.val.fst.val, d.val.val.snd.val)) equal
  exact original

/-- The actual original cut has no additional edges hidden beyond the
induced patch. Only an injection is needed for the cardinal bound. -/
theorem boundary_card_bound
    (patch : Patch (patchData data side boundary).toRotationSystem) :
    (GraphShoreIncidenceCount.edgeBoundary data {v | interiorSide data side boundary v}).card +
      (degreeTwo (patchData data side boundary).toRotationSystem).card ≤ boundary.walk.length := by
  have injection := Fintype.card_le_of_injective
    (inwardPort data side boundary) (inwardPort_injective data side boundary)
  have budget := PatchInteriorDensity.interior_port_bound
    (patchData data side boundary) patch boundary.walk boundary.cycle boundary.darts
  have length : (boundaryVertices (patchData data side boundary).toRotationSystem).card =
      boundary.walk.length := by
    exact patch.boundary_partition.trans patch.outer_length.symm |>.trans
      (graph_outer_length data side boundary)
  have count := GraphShoreIncidenceCount.edgeBoundary_card data
    {v | interiorSide data side boundary v}
  have same : Fintype.card (BoundaryDart data.toRotationSystem
      (fun v => v ∈ ({w | interiorSide data side boundary w} : Set V))) =
      Fintype.card (BoundaryDart data.toRotationSystem (interiorSide data side boundary)) :=
    Fintype.card_congr (Equiv.refl _)
  omega

theorem interior_cycle
    (patch : Patch (patchData data side boundary).toRotationSystem)
    (faceLower : ∀ f ∈ innerFaces (patchData data side boundary).toRotationSystem,
      5 ≤ (orbitFaceDarts (patchData data side boundary).toRotationSystem f).card)
    (small : (degreeTwo (patchData data side boundary).toRotationSystem).card ≤ 4) :
    HasCycleOnSide G (interiorSide data side boundary) := by
  obtain ⟨root, away, q, cycle, allAway⟩ := PatchInteriorDensity.has_cycle_interior
    (patchData data side boundary) patch faceLower small boundary.walk boundary.cycle boundary.darts
  let inclusion := (SimpleGraph.Embedding.induce (G := G) side).toHom
  refine ⟨root.val, ⟨root.property, away⟩, q.map inclusion,
    cycle.map (fun _ _ equal => Subtype.ext equal), ?_⟩
  intro v member
  have mapped : v ∈ q.support.map inclusion := q.support_map inclusion ▸ member
  obtain ⟨w, onCycle, equal⟩ := List.mem_map.mp mapped
  rw [← equal]
  exact ⟨w.property, allAway w onCycle⟩

/-- At least the actual root boundary vertex is lost. The cardinal
decrease is in the original source, not merely a dart presentation. -/
theorem interior_card_lt :
    Nat.card {v : V // interiorSide data side boundary v} < Nat.card side := by
  let map : {v : V // interiorSide data side boundary v} → side :=
    fun v => ⟨v.val, v.property.choose⟩
  have injective : Function.Injective map := by
    intro v w equal
    exact Subtype.ext (congrArg (fun v : side => v.val) equal)
  have rootBoundary : boundary.root.fst ∈
      boundaryVertices (patchData data side boundary).toRotationSystem := by
    apply Finset.mem_image.mpr
    refine ⟨boundary.root, ?_, rfl⟩
    apply (mem_orbitFaceDarts_iff (patchData data side boundary).toRotationSystem _ _).mpr
    rfl
  have absent : boundary.root.fst ∉ Set.range map := by
    rintro ⟨v, equal⟩
    have away := v.property.choose_spec
    have same : (⟨v.val, v.property.choose⟩ : side) = boundary.root.fst := equal
    exact away (same.symm ▸ rootBoundary)
  have strict := Fintype.card_lt_of_injective_of_notMem map injective absent
  simpa only [Nat.card_eq_fintype_card] using strict

/-- The inward cut has the original edge support, actual cycles on both
sides and a strictly smaller chosen shore. Its width bound is derived
from the patch, rather than supplied as a new combinatorial certificate. -/
theorem smaller_cut
    (patch : Patch (patchData data side boundary).toRotationSystem)
    (faceLower : ∀ f ∈ innerFaces (patchData data side boundary).toRotationSystem,
      5 ≤ (orbitFaceDarts (patchData data side boundary).toRotationSystem f).card)
    (opposite : HasCycleOnSide G (fun v => v ∉ side))
    (k : Nat) (ports : (degreeTwo (patchData data side boundary).toRotationSystem).card = k)
    (small : k ≤ 4) (short : boundary.walk.length ≤ 2 * k) :
    ∃ cut : SmallCyclicEdgeCut G,
      cut.edgeCut.card + k ≤ boundary.walk.length ∧
      cut.edgeCut.card ≤ k ∧
      Nat.card {v : V // cut.side v} < Nat.card side := by
  have budget := boundary_card_bound data side boundary patch
  rw [ports] at budget
  have width : (GraphShoreIncidenceCount.edgeBoundary data
      {v | interiorSide data side boundary v}).card ≤ k := by omega
  let cut : SmallCyclicEdgeCut G :=
    { edgeCut := GraphShoreIncidenceCount.edgeBoundary data {v | interiorSide data side boundary v}
      side := interiorSide data side boundary
      hcut_eq := GraphShoreIncidenceCount.mem_edgeBoundary data _
      hcard_le_four := width.trans small
      hinside_cycle := interior_cycle data side boundary patch faceLower (by omega)
      houtside_cycle := HasCycleOnSide.mono
        (fun _ outside inner => outside inner.choose) opposite }
  exact ⟨cut, budget, width, interior_card_lt data side boundary⟩

end
end Mettapedia.GraphTheory.FourColor.PlanePatchInwardCut
