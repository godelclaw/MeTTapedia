import MettapediaFourColor.NativeRouteEdges

/-!
# Exact edge coverage by the supplied paths

The route index is a bijection with the selected forest's actual edges.
Thus later parity sums count every selected incidence once, including
vertices shared by the two consecutive edges of one path.
-/

namespace FourColor.NativeRouteEdges

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation SphericalParityRoutes

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

theorem edge_position {W : Type*} {K : SimpleGraph W} {u v : W}
    (p : K.Walk u v) {e : Sym2 W} (member : e ∈ p.edges) :
    ∃ i, i < p.length ∧ e = s(p.getVert i, p.getVert (i + 1)) := by
  induction p with
  | nil => simp at member
  | @cons u v w h p ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at member
    rcases member with first | later
    · exact ⟨0, by simp, by simpa using first⟩
    · obtain ⟨i, bound, eq⟩ := ih later
      refine ⟨i + 1, by simp; omega, ?_⟩
      simpa only [SimpleGraph.Walk.getVert_cons_succ] using eq

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (rotation : Data G)
  (H : SimpleGraph V) (sub : H ≤ G)
  (routes : ∀ c : H.ConnectedComponent, Route G rotation H sub c)

theorem covers_edge {a b : V} (adjacent : H.Adj a b) :
    ∃ i : Index G rotation H sub routes, (dart G rotation H sub routes i).edge = s(a,b) := by
  let c := H.connectedComponentMk a
  let x : c := ⟨a, rfl⟩
  let y : c := ⟨b, (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj adjacent).symm⟩
  have actual : c.toSimpleGraph.Adj x y := adjacent
  have member := (routes c).allEdges actual
  obtain ⟨i, bound, eq⟩ := edge_position (routes c).path member
  refine ⟨⟨c, ⟨i, bound⟩⟩, ?_⟩
  have ambient := congrArg (Sym2.map (fun v : c => v.val)) eq
  simpa [Sym2.map_mk, dart, SimpleGraph.Dart.edge, x, y] using ambient.symm

theorem edge_image :
    Finset.univ.image (fun i : Index G rotation H sub routes =>
      (dart G rotation H sub routes i).edge) = H.edgeFinset := by
  ext e
  constructor
  · intro member
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp member
    exact H.mem_edgeFinset.mpr (selected G rotation H sub routes i)
  · intro member
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨i, eq⟩ := covers_edge G rotation H sub routes (H.mem_edgeFinset.mp member)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, eq⟩

theorem edge_count : Fintype.card (Index G rotation H sub routes) = H.edgeFinset.card := by
  rw [← edge_image G rotation H sub routes,
    Finset.card_image_of_injective _ (edge_injective G rotation H sub routes)]
  simp

end
end FourColor.NativeRouteEdges
