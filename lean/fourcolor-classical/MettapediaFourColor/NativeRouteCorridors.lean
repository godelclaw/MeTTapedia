import MettapediaFourColor.NativeRefinementGraph
import MettapediaFourColor.NativeRouteJunctions
import MettapediaFourColor.MatchedRefinementCorridors

/-!
# All supplied routes form one independent family of native corridors

Different selected edges either have disjoint endpoints or meet at a
consecutive path junction. The same face choice is used at both ends.
The resulting fine centres are jointly distinct and pairwise nonadjacent.
-/

namespace FourColor.NativeRouteEdges

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation SphericalParityRoutes
open NativeCorridorFlanks NativeTriangularCharts EulerianSphere
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open TriangularRefinementCoordinates

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (H : SimpleGraph V) (sub : H ≤ G)
  (routes : ∀ c : H.ConnectedComponent, Route G rotation H sub c)
  (choice : H.ConnectedComponent → ℕ → Bool)
variable (chosenCell : Index G rotation H sub routes → OrbitFace rotation.toRotationSystem)
  (root : OrbitFace rotation.toRotationSystem → G.Dart)
  (root_face : ∀ f, dartOrbitFace rotation.toRotationSystem (root f) = f)
  (agrees : ∀ i, root (chosenCell i) =
    faceDart G rotation H sub routes choice i)

local notation "R" => rotation.toRotationSystem
local notation "geom" => ofSimple rotation sphere
local notation "coarseMap" => coarse R geom root root_face
local notation "L" => labels R geom root root_face
local notation "cells" => chosenCell

variable (compatible : ∀ c, NativePathChoices.Compatible rotation
    ((routes c).path.map (inclusion G H sub c)) (choice c))
  (noTriangle : ∀ v a b, H.Adj v a → H.Adj v b → ¬ G.Adj a b)
  (m : ℕ) [NeZero m] (large : 2 ≤ m)
  (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided
    (TriangularRefinement.map (k := 3 * m)
      (coarse rotation.toRotationSystem (ofSimple rotation sphere) root root_face)))

include agrees compatible noTriangle large two

theorem different_corridors (i j : Index G rotation H sub routes) (different : i ≠ j)
    (p q : Fin m × Bool) :
    corridorCentre (A := coarseMap) m (cells i) p.1 p.2 ≠
        corridorCentre (A := coarseMap) m (cells j) q.1 q.2 ∧
      ¬ (refinementGraph R geom root root_face (3 * m) two).Adj
        (corridorCentre (A := coarseMap) m (cells i) p.1 p.2)
        (corridorCentre (A := coarseMap) m (cells j) q.1 q.2) := by
  have turn (i j : Index G rotation H sub routes)
      (joined : (dart G rotation H sub routes i).snd = (dart G rotation H sub routes j).fst)
      (p q : Fin m × Bool) :
      corridorCentre (A := coarseMap) m (cells i) p.1 p.2 ≠
          corridorCentre (A := coarseMap) m (cells j) q.1 q.2 ∧
        ¬ (refinementGraph R geom root root_face (3 * m) two).Adj
          (corridorCentre (A := coarseMap) m (cells i) p.1 p.2)
          (corridorCentre (A := coarseMap) m (cells j) q.1 q.2) := by
    have noShortcut : ¬ G.Adj (dart G rotation H sub routes i).fst
        (dart G rotation H sub routes j).snd := by
      apply noTriangle (dart G rotation H sub routes j).fst
      · rw [← joined]
        exact (selected G rotation H sub routes i).symm
      · exact selected G rotation H sub routes j
    exact joined_corridors G rotation sphere root root_face
      (dart G rotation H sub routes i) (dart G rotation H sub routes j) joined
      (joined_outer_distinct G rotation H sub routes i j joined) noShortcut
      (choice i.1 i.2.val) (choice j.1 j.2.val)
      (joined_choices G rotation H sub routes choice compatible i j joined)
      (cells i) (cells j) (agrees i) (agrees j) m two p.1 q.1 p.2 q.2
  by_cases forward : (dart G rotation H sub routes i).snd = (dart G rotation H sub routes j).fst
  · exact turn i j forward p q
  by_cases reverse : (dart G rotation H sub routes j).snd = (dart G rotation H sub routes i).fst
  · have result := turn j i reverse q p
    exact ⟨Ne.symm result.1, fun adjacent => result.2 adjacent.symm⟩
  have first : (dart G rotation H sub routes i).fst ≠ (dart G rotation H sub routes j).fst :=
    fun same => different (sources_injective G rotation H sub routes same)
  have last : (dart G rotation H sub routes i).snd ≠ (dart G rotation H sub routes j).snd :=
    fun same => different (targets_injective G rotation H sub routes same)
  apply corridors_separated m L large two (cells i) (cells j)
    (labels_injective R geom root root_face (cells i)) _ p.1 q.1 p.2 q.2
  intro s
  have i0 := root_corner_zero G rotation sphere root root_face (cells i)
  have i1 := root_corner_one G rotation sphere root root_face (cells i)
  have j0 := root_corner_zero G rotation sphere root root_face (cells j)
  have j1 := root_corner_one G rotation sphere root root_face (cells j)
  rw [agrees i] at i0 i1
  rw [agrees j] at j0 j1
  fin_cases s
  all_goals rw [i0,i1]
  · change (L).vertex (cells j,0) ≠ (faceDart G rotation H sub routes choice i).fst ∧
      (L).vertex (cells j,0) ≠ (faceDart G rotation H sub routes choice i).snd
    rw [j0]
    unfold faceDart
    split_ifs <;> constructor
    all_goals first
      | exact first
      | exact Ne.symm first
      | exact last
      | exact Ne.symm last
      | exact forward
      | exact Ne.symm forward
      | exact reverse
  · change (L).vertex (cells j,1) ≠ (faceDart G rotation H sub routes choice i).fst ∧
      (L).vertex (cells j,1) ≠ (faceDart G rotation H sub routes choice i).snd
    rw [j1]
    unfold faceDart
    split_ifs <;> constructor
    all_goals first
      | exact first
      | exact Ne.symm first
      | exact last
      | exact Ne.symm last
      | exact forward
      | exact Ne.symm forward
      | exact reverse

theorem route_centres_injective : Function.Injective
    (fun p : Index G rotation H sub routes × (Fin m × Bool) =>
      corridorCentre (A := coarseMap) m (cells p.1) p.2.1 p.2.2) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ same
  by_cases eq : i = j
  · subst j
    exact Prod.ext rfl (corridor_centres_injective m L (cells i)
      (labels_injective R geom root root_face (cells i)) same)
  · exact False.elim ((different_corridors G rotation sphere H sub routes choice
      chosenCell root root_face agrees compatible noTriangle m large two i j eq p q).1 same)

theorem route_centres_independent (p q : Index G rotation H sub routes × (Fin m × Bool)) :
    ¬ (refinementGraph R geom root root_face (3 * m) two).Adj
      (corridorCentre (A := coarseMap) m (cells p.1) p.2.1 p.2.2)
      (corridorCentre (A := coarseMap) m (cells q.1) q.2.1 q.2.2) := by
  by_cases eq : p.1 = q.1
  · rw [eq]
    exact corridor_centres_independent m L (cells q.1)
      (labels_injective R geom root root_face (cells q.1)) two _ _ _ _
  · exact (different_corridors G rotation sphere H sub routes choice chosenCell root root_face
      agrees compatible noTriangle m large two p.1 q.1 eq p.2 q.2).2

end
end FourColor.NativeRouteEdges
