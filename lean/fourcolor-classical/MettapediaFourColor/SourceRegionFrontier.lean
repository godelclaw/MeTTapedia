import MettapediaFourColor.SourceFaceFrontier
import MettapediaFourColor.SourceRegionLowerRank

/-!
# The literal frontier of an original vertex region

The selected faces are the original triangles wholly inside the region.
Their mixed vertices lie inside the region and have actual neighbours
outside it. Removing that frontier preserves a connected complement.
Each actual dual cut edge is an original edge of the frontier graph.
-/
namespace FourColor.SourceRegionFrontier

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24PlanarBondBoundaryOrder GoertzelV24CubicSmallBoundaryCycle
open NativeTriangularDual EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (side : V → Prop)

local notation "R" => rotation.toRotationSystem
local notation "F" => SourceRegionEuler.faces rotation side

def boundary : Finset V := SourceFaceFrontier.vertices rotation F

def interior (v : V) : Prop := side v ∧ v ∉ boundary rotation side

theorem boundary_inside (v : V) (member : v ∈ boundary rotation side) : side v := by
  obtain ⟨d,selected,rfl⟩ := Finset.mem_image.mp member
  have pure := (mem_orbitFacesAllOnSide_iff R side _).mp
    ((Finset.mem_filter.mp selected).2.1)
  exact pure d ((mem_orbitFaceDarts_iff R _ d).mpr rfl)

include sphere in
theorem boundary_near_outside (v : V) (member : v ∈ boundary rotation side) :
    ∃ w, ¬ side w ∧ G.Adj v w := by
  obtain ⟨d,selected,rfl⟩ := Finset.mem_image.mp member
  obtain ⟨pure,notPure⟩ := (Finset.mem_filter.mp selected).2
  have inside : side d.fst := (mem_orbitFacesAllOnSide_iff R side _).mp pure d
    ((mem_orbitFaceDarts_iff R _ d).mpr rfl)
  have absent : ¬ OrbitFaceAllOnSide R side (dartOrbitFace R d.symm) := by
    simpa only [mem_orbitFacesAllOnSide_iff] using notPure
  unfold OrbitFaceAllOnSide at absent
  push Not at absent
  obtain ⟨e,onFace,outside⟩ := absent
  change ¬ side e.fst at outside
  have same := (mem_orbitFaceDarts_iff R _ e).mp onFace
  have start : ((R).phi d.symm).fst = d.fst := (R).vert_rho _
  have edge := TriangularFaceVertices.source_adjacent R (ofSimple rotation sphere)
    (a := (R).phi d.symm) (b := e)
    (by simpa only [dartOrbitFace_phi_eq] using same.symm)
    (by
      change ((R).phi d.symm).fst ≠ e.fst
      rw [start]
      exact fun equal => outside (equal ▸ inside))
  rw [EulerianSimpleColouring.primal] at edge
  change G.Adj ((R).phi d.symm).fst e.fst at edge
  rw [start] at edge
  exact ⟨e.fst,outside,edge⟩

include sphere in
theorem exits_endpoints (d : G.Dart) (member : d ∈ SourceFaceFrontier.exits rotation F) :
    d.fst ∈ boundary rotation side ∧ d.snd ∈ boundary rotation side := by
  obtain ⟨pure,notPure⟩ := (Finset.mem_filter.mp member).2
  refine ⟨Finset.mem_image.mpr ⟨d,member,rfl⟩,?_⟩
  apply SourceFaceFrontier.mixed_mem rotation sphere F d.snd
  · refine ⟨(R).phi d,(R).vert_rho _,?_⟩
    simpa only [dartOrbitFace_phi_eq] using pure
  · exact ⟨d.symm,rfl,notPure⟩

include sphere in
theorem boundary_edges : (SourceFaceFrontier.exits rotation F).card ≤
    Nat.card (G.induce (boundary rotation side : Set V)).edgeSet := by
  let encode : {d : G.Dart // d ∈ SourceFaceFrontier.exits rotation F} →
      (G.induce (boundary rotation side : Set V)).edgeSet := fun d =>
    ⟨s(⟨d.val.fst,(exits_endpoints rotation sphere side d.val d.property).1⟩,
      ⟨d.val.snd,(exits_endpoints rotation sphere side d.val d.property).2⟩),d.val.adj⟩
  have injective : Function.Injective encode := by
    intro a b same
    have raw := congrArg (fun e : (G.induce (boundary rotation side : Set V)).edgeSet =>
      Sym2.map Subtype.val e.val) same
    change a.val.edge = b.val.edge at raw
    apply Subtype.ext
    rcases (SimpleGraph.dart_edge_eq_iff a.val b.val).mp raw with forward | reverse
    · exact forward
    · have selected := (Finset.mem_filter.mp a.property).2.1
      have unselected := (Finset.mem_filter.mp b.property).2.2
      exact (unselected (reverse ▸ selected)).elim
  have count := Fintype.card_le_of_injective encode injective
  rw [Fintype.card_coe] at count
  simpa only [Nat.card_eq_fintype_card] using count

include sphere in
theorem exterior_connected (outside : (G.induce {v | ¬ side v}).Connected) :
    (G.induce {v | ¬ interior rotation side v}).Connected := by
  let embed : (G.induce {v | ¬ side v}) →g
      G.induce {v | ¬ interior rotation side v} :=
    ⟨fun v => ⟨v.val,fun member => v.property member.1⟩,fun edge => edge⟩
  obtain ⟨root⟩ := outside.nonempty
  have reaches (v : {v | ¬ interior rotation side v}) :
      (G.induce {v | ¬ interior rotation side v}).Reachable v (embed root) := by
    by_cases away : ¬ side v.val
    · exact (outside ⟨v.val,away⟩ root).map embed
    · have member : v.val ∈ boundary rotation side := by
        by_contra absent
        exact v.property ⟨not_not.mp away,absent⟩
      obtain ⟨w,off,edge⟩ := boundary_near_outside rotation sphere side v.val member
      have adjacent : (G.induce {v | ¬ interior rotation side v}).Adj v
          (embed ⟨w,off⟩) := edge
      exact adjacent.reachable.trans ((outside ⟨w,off⟩ root).map embed)
  let : Nonempty {v | ¬ interior rotation side v} := ⟨embed root⟩
  exact ⟨fun u v => (reaches u).trans (reaches v).symm⟩

theorem vertex_partition : Nat.card {v // interior rotation side v} +
    (boundary rotation side).card = Nat.card {v // side v} := by
  have partition := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter side) (fun v => v ∈ boundary rotation side)
  have boundaryFilter : (Finset.univ.filter side).filter
      (fun v => v ∈ boundary rotation side) = boundary rotation side := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨And.right,fun member => ⟨boundary_inside rotation side v member,member⟩⟩
  rw [boundaryFilter] at partition
  simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.filter_filter,
    interior,add_comm] using partition

end
end FourColor.SourceRegionFrontier
