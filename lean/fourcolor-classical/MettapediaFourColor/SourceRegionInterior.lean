import MettapediaFourColor.SourceRegionSixBoundary

/-!
# Tight six-edge regions have an actual closed interior

Every original edge internal to the region meets a wholly internal
triangle. Thus a region vertex incident to an exterior edge belongs to
the literal mixed frontier. Vertices off that frontier have no neighbours
outside the original region. The frontier has at most six vertices and
its induced original graph contains at least six edges.
-/
namespace FourColor.SourceRegionInterior

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24PlanarBondBoundaryOrder EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (side : V → Prop) (inside : (G.induce {v | side v}).Connected)
  (outside : (G.induce {v | ¬ side v}).Connected)
  (many : 7 ≤ Nat.card {v // side v}) (opposite : 7 ≤ Nat.card {v // ¬ side v})
  (tight : Nat.card (G.induce {v | side v}).edgeSet + 9 = 3 * Nat.card {v // side v})

local notation "R" => rotation.toRotationSystem
local notation "F" => SourceRegionEuler.faces rotation side
local notation "B" => SourceRegionFrontier.boundary rotation side

private theorem face_at_vertex {u v : V} (edge : G.Adj u v) (f : OrbitFace R)
    (member : (⟨s(u, v), edge⟩ : G.edgeSet) ∈ orbitFaceBoundary R f) :
    ∃ d : G.Dart, d.fst = u ∧ dartOrbitFace R d = f := by
  obtain ⟨d,onFace,onEdge⟩ := (mem_orbitFaceBoundary_iff R f _).mp member
  have face := (mem_orbitFaceDarts_iff R f d).mp onFace
  have raw := congrArg Subtype.val onEdge
  change d.edge = s(u,v) at raw
  have endpoint : u ∈ d.edge := by rw [raw]; exact Sym2.mem_mk_left _ _
  rcases Sym2.mem_iff.mp endpoint with first | second
  · exact ⟨d,first.symm,face⟩
  · exact ⟨(R).phi d,((R).vert_rho _).trans second.symm,
      (dartOrbitFace_phi_eq R d).trans face⟩

include sphere degrees inside outside many opposite tight in
theorem closed (u : V) (member : SourceRegionFrontier.interior rotation side u)
    (v : V) (edge : G.Adj u v) : side v := by
  by_contra absent
  let : Nontrivial {v | side v} := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card]
    change 1 < Nat.card {v // side v}
    omega)
  obtain ⟨w,within⟩ := inside.preconnected.exists_adj_of_nontrivial ⟨u,member.1⟩
  obtain ⟨f,pure,covered⟩ := SourceRegionSixBoundary.covered rotation sphere degrees side
    inside outside many opposite tight u w.val member.1 w.property within
  obtain ⟨d,atVertex,onFace⟩ := face_at_vertex rotation within f covered
  let e : G.Dart := ⟨(u,v),edge⟩
  have notPure : dartOrbitFace R e ∉ F := by
    intro selected
    have all := (mem_orbitFacesAllOnSide_iff R side _).mp selected
    have after : (R).phi e ∈ orbitFaceDarts R (dartOrbitFace R e) :=
      (mem_orbitFaceDarts_iff R _ _).mpr (dartOrbitFace_phi_eq R e)
    have atNext : ((R).phi e).fst = v := (R).vert_rho _
    exact absent (atNext ▸ all _ after)
  apply member.2
  exact SourceFaceFrontier.mixed_mem rotation sphere F u
    ⟨d,atVertex,onFace ▸ pure⟩ ⟨e,rfl,notPure⟩

include sphere degrees inside outside many opposite tight in
theorem boundary_count : (B).card ≤ 6 := by
  have bound := SourceFaceFrontier.vertices_card rotation sphere (NativeFiveSixDual.low degrees) F
  rw [(SourceRegionSixBoundary.count rotation sphere degrees side inside outside many
    opposite tight).1] at bound
  exact bound

include sphere degrees inside outside many opposite tight in
theorem boundary_edges : 6 ≤ Nat.card (G.induce (B : Set V)).edgeSet := by
  have bound := SourceRegionFrontier.boundary_edges rotation sphere side
  rw [SourceFaceFrontier.exits_card rotation sphere (NativeFiveSixDual.low degrees),
    (SourceRegionSixBoundary.count rotation sphere degrees side inside outside many
      opposite tight).1] at bound
  exact bound

end
end FourColor.SourceRegionInterior
