import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Connectedness from one boundary component

In a connected ambient graph, an induced region is connected if all its
vertices adjacent to the complement can reach the same actual root inside
the region. An ambient path either stays inside or first meets that boundary.
-/

namespace FourColor.ConnectedRegionBoundary

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V) (region : Set V) (root : region)

theorem connected (ambient : G.Connected)
    (boundary : ∀ u, u ∉ region → ∀ v : region, G.Adj u v.val →
      (G.induce region).Reachable v root) : (G.induce region).Connected := by
  classical
  have follow {a b : V} (path : G.Walk a b) : b = root.val → ∀ live : a ∈ region,
      (G.induce region).Reachable ⟨a, live⟩ root := by
    induction path with
    | @nil a => intro finish live; subst a; exact .refl _
    | @cons a b c edge tail ih =>
      intro finish live
      by_cases next : b ∈ region
      · exact (show (G.induce region).Adj ⟨a, live⟩ ⟨b, next⟩ from edge).reachable.trans
          (ih finish next)
      · exact boundary b next ⟨a, live⟩ edge.symm
  have all (v : region) : (G.induce region).Reachable v root := by
    obtain ⟨path⟩ := ambient.preconnected v.val root.val
    exact follow path rfl v.property
  let : Nonempty region := ⟨root⟩
  exact ⟨fun x y => (all x).trans (all y).symm⟩

end FourColor.ConnectedRegionBoundary
