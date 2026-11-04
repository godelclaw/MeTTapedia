import MettapediaFourColor.NativePathChoices
import MettapediaFourColor.DegreeTwoPathComponents

/-!
# Geometrically supplied paths with compatible native face choices

Minimum parity selection on a degree-five/six spherical triangulation
produces actual disjoint paths. Each component's path contains every one
of its selected edges, ends at degree-five vertices when nontrivial, and
admits coordinated choices of the incident oriented faces at every turn.
This is a supply theorem; construction of the fine quotient is separate.
-/

namespace FourColor.SphericalParityRoutes

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open DegreeTwoPathComponents

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (rotation : Data G)

def inclusion (H : SimpleGraph V) (sub : H ≤ G) (c : H.ConnectedComponent) :
    c.toSimpleGraph →g G where
  toFun := Subtype.val
  map_rel' := fun h => sub h

structure Route (H : SimpleGraph V) (sub : H ≤ G) (c : H.ConnectedComponent) where
  first : c
  last : c
  path : c.toSimpleGraph.Walk first last
  simple : path.IsPath
  whole : ∀ v, v ∈ path.support
  allEdges : ∀ {v w : c}, c.toSimpleGraph.Adj v w → s(v, w) ∈ path.edges
  endpoints : ¬ path.Nil → G.degree first.val = 5 ∧ G.degree last.val = 5
  choices : ∀ initial : Bool, ∃ f : ℕ → Bool, f 0 = initial ∧
    NativePathChoices.Compatible rotation (path.map (inclusion G H sub c)) f

theorem supplied_routes_no_triangle (sphere : SphericalSixStarSupply.Sphere G rotation)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6) :
    ∃ (H : SimpleGraph V) (sub : H ≤ G), H.IsAcyclic ∧
      (∀ v, H.degree v ≤ 2) ∧ (∀ v, H.degree v = 1 ↔ G.degree v = 5) ∧
      (∀ v a b, H.Adj v a → H.Adj v b → ¬ G.Adj a b) ∧
      ∀ c : H.ConnectedComponent, Nonempty (Route G rotation H sub c) := by
  obtain ⟨H, sub, acyclic, bound, leaves, noTriangle⟩ :=
    SphericalParitySelection.supplied_forest G rotation sphere degrees
  refine ⟨H, sub, acyclic, bound, leaves, noTriangle, ?_⟩
  intro c
  obtain ⟨u, v, p, path, whole⟩ := component_path H
    (fun v => (H.degree_instance_independent v _ _).trans_le (bound v)) c
  have componentBound (x : c) : c.toSimpleGraph.degree x ≤ 2 := by
    exact ((c.toSimpleGraph.degree_instance_independent x _ _).trans
      (component_degree H c x)).trans_le
      ((H.degree_instance_independent x.val _ _).trans_le (bound x.val))
  have tree := acyclic.isTree_connectedComponent c
  refine ⟨{ first := u
            last := v
            path := p
            simple := path
            whole := whole
            allEdges := fun adjacent => spanning_path_edges c.toSimpleGraph
              (fun x => (c.toSimpleGraph.degree_instance_independent x _ _).trans_le
                (componentBound x)) tree.isAcyclic p path whole adjacent
            endpoints := ?_
            choices := ?_ }⟩
  · intro nonempty
    obtain ⟨first, last⟩ := endpoint_degree_one c.toSimpleGraph tree.isAcyclic p path whole nonempty
    have firstH : H.degree u.val = 1 :=
      (H.degree_instance_independent u.val _ _).trans
        ((component_degree H c u).symm.trans
          ((c.toSimpleGraph.degree_instance_independent u _ _).trans first))
    have lastH : H.degree v.val = 1 :=
      (H.degree_instance_independent v.val _ _).trans
        ((component_degree H c v).symm.trans
          ((c.toSimpleGraph.degree_instance_independent v _ _).trans last))
    exact ⟨(leaves u.val).mp firstH, (leaves v.val).mp lastH⟩
  · intro initial
    apply NativePathChoices.choose rotation sphere degrees
      (p.map (inclusion G H sub c)) (path.map Subtype.val_injective) _ initial
    intro i hi
    simp only [SimpleGraph.Walk.length_map] at hi
    simp only [SimpleGraph.Walk.getVert_map]
    exact noTriangle (p.getVert (i + 1)).val (p.getVert i).val (p.getVert (i + 2)).val
      (p.adj_getVert_succ (by omega)).symm (p.adj_getVert_succ hi)

/-- The path supply projection, retaining the original interface. -/
theorem supplied_routes (sphere : SphericalSixStarSupply.Sphere G rotation)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6) :
    ∃ (H : SimpleGraph V) (sub : H ≤ G), H.IsAcyclic ∧
      (∀ v, H.degree v ≤ 2) ∧ (∀ v, H.degree v = 1 ↔ G.degree v = 5) ∧
      ∀ c : H.ConnectedComponent, Nonempty (Route G rotation H sub c) := by
  obtain ⟨H, sub, acyclic, bound, leaves, _, routes⟩ :=
    supplied_routes_no_triangle G rotation sphere degrees
  exact ⟨H, sub, acyclic, bound, leaves, routes⟩

end
end FourColor.SphericalParityRoutes
