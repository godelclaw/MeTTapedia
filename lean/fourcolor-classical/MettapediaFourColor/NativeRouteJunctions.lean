import MettapediaFourColor.NativeRouteCoverage

/-!
# Shared endpoints are precisely the consecutive route junctions

The whole simple paths use each selected edge once. Two different edges
cannot share their initial endpoints or their final endpoints. If one ends
where the other starts, the shared face choices satisfy the already supplied
native link separation at that actual vertex.
-/

namespace FourColor.NativeRouteEdges

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation SphericalParityRoutes
open NativeCorridorFlanks

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (rotation : Data G)
  (H : SimpleGraph V) (sub : H ≤ G)
  (routes : ∀ c : H.ConnectedComponent, Route G rotation H sub c)

theorem sources_injective : Function.Injective (fun i => (dart G rotation H sub routes i).fst) := by
  rintro ⟨c,i⟩ ⟨d,j⟩ same
  have components : c = d := (source_component G rotation H sub routes ⟨c,i⟩).symm.trans
    ((congrArg H.connectedComponentMk same).trans
      (source_component G rotation H sub routes ⟨d,j⟩))
  subst d
  have eq := (routes c).simple.getVert_injOn (by simp) (by simp) (Subtype.ext same)
  exact congrArg (Sigma.mk c) (Fin.ext eq)

theorem targets_injective : Function.Injective (fun i => (dart G rotation H sub routes i).snd) := by
  rintro ⟨c,i⟩ ⟨d,j⟩ same
  have components : c = d := (target_component G rotation H sub routes ⟨c,i⟩).symm.trans
    ((congrArg H.connectedComponentMk same).trans
      (target_component G rotation H sub routes ⟨d,j⟩))
  subst d
  have eq : i.val + 1 = j.val + 1 :=
    (routes c).simple.getVert_injOn (by simp) (by simp) (Subtype.ext same)
  exact congrArg (Sigma.mk c) (Fin.ext (by omega))

theorem never_opposite (i j : Index G rotation H sub routes) :
    dart G rotation H sub routes i ≠ (dart G rotation H sub routes j).symm := by
  intro same
  have edges := congrArg SimpleGraph.Dart.edge same
  simp only [SimpleGraph.Dart.edge_symm] at edges
  have indices := edge_injective G rotation H sub routes edges
  subst j
  exact (dart G rotation H sub routes i).adj.ne
    (congrArg (fun d : G.Dart => d.fst) same)

theorem joined_outer_distinct (i j : Index G rotation H sub routes)
    (joined : (dart G rotation H sub routes i).snd = (dart G rotation H sub routes j).fst) :
    (dart G rotation H sub routes i).fst ≠ (dart G rotation H sub routes j).snd := by
  intro same
  apply never_opposite G rotation H sub routes i j
  apply SimpleGraph.Dart.ext
  exact Prod.ext same joined

variable (choice : H.ConnectedComponent → ℕ → Bool)
  (compatible : ∀ c, NativePathChoices.Compatible rotation
    ((routes c).path.map (inclusion G H sub c)) (choice c))

include compatible

theorem joined_choices (i j : Index G rotation H sub routes)
    (joined : (dart G rotation H sub routes i).snd = (dart G rotation H sub routes j).fst) :
    Separated G rotation (dart G rotation H sub routes j).fst
      (endDirection G rotation (dart G rotation H sub routes i) (choice i.1 i.2.val))
      (startDirection G rotation (dart G rotation H sub routes j) (choice j.1 j.2.val)) := by
  rcases i with ⟨c,i⟩
  rcases j with ⟨d,j⟩
  have components : c = d := (target_component G rotation H sub routes ⟨c,i⟩).symm.trans
    ((congrArg H.connectedComponentMk joined).trans
      (source_component G rotation H sub routes ⟨d,j⟩))
  subst d
  have indices : i.val + 1 = j.val :=
    (routes c).simple.getVert_injOn (by simp) (by simp) (Subtype.ext joined)
  have bound : i.val + 1 < (routes c).path.length := by rw [indices]; exact j.isLt
  have safe := compatible c i.val (by simpa using bound)
  simp only [NativePathChoices.edge, SimpleGraph.Walk.getVert_map] at safe
  change Separated G rotation ((routes c).path.getVert (i.val+1)).val
    (endDirection G rotation (dart G rotation H sub routes ⟨c,i⟩) (choice c i.val))
    (startDirection G rotation
      (dart G rotation H sub routes ⟨c,⟨i.val+1,bound⟩⟩) (choice c (i.val+1))) at safe
  have next : (⟨i.val+1,bound⟩ : Fin (routes c).path.length) = j := Fin.ext indices
  rw [next, indices] at safe
  exact safe

end
end FourColor.NativeRouteEdges
