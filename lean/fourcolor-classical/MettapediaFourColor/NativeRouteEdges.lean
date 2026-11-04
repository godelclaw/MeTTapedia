import MettapediaFourColor.SphericalParityRoutes
import MettapediaFourColor.SelectedFaceCharts

/-!
# A single faithful edge index for the supplied path components

Each selected edge occurs once, with its actual endpoints. Reversing an
edge to choose its other incident face preserves this uniqueness. Thus all
component choices can root the original triangular cells simultaneously.
-/

namespace FourColor.NativeRouteEdges

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open SphericalParityRoutes GoertzelV24FaceOrbitIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (rotation : Data G)
  (H : SimpleGraph V) (sub : H ≤ G)
  (routes : ∀ c : H.ConnectedComponent, Route G rotation H sub c)

abbrev Index := (c : H.ConnectedComponent) × Fin (routes c).path.length

def dart (i : Index G rotation H sub routes) : G.Dart :=
  ⟨(((routes i.1).path.getVert i.2.val).val,
      ((routes i.1).path.getVert (i.2.val + 1)).val),
    sub ((routes i.1).path.adj_getVert_succ i.2.isLt)⟩

theorem selected (i : Index G rotation H sub routes) :
    H.Adj (dart G rotation H sub routes i).fst (dart G rotation H sub routes i).snd :=
  (routes i.1).path.adj_getVert_succ i.2.isLt

theorem source_component (i : Index G rotation H sub routes) :
    H.connectedComponentMk (dart G rotation H sub routes i).fst = i.1 :=
  ((routes i.1).path.getVert i.2.val).property

theorem target_component (i : Index G rotation H sub routes) :
    H.connectedComponentMk (dart G rotation H sub routes i).snd = i.1 :=
  ((routes i.1).path.getVert (i.2.val + 1)).property

theorem edge_injective : Function.Injective (fun i => (dart G rotation H sub routes i).edge) := by
  rintro ⟨c,i⟩ ⟨d,j⟩ same
  rcases G.dart_edge_eq_iff _ _ |>.mp same with forward | reverse
  · have first := congrArg (fun x : G.Dart => x.fst) forward
    have components : c = d :=
      (source_component G rotation H sub routes ⟨c,i⟩).symm.trans
        ((congrArg H.connectedComponentMk first).trans
          (source_component G rotation H sub routes ⟨d,j⟩))
    subst d
    have eq : i.val = j.val := (routes c).simple.getVert_injOn
      (by simp) (by simp) (Subtype.ext first)
    exact congrArg (Sigma.mk c) (Fin.ext eq)
  · have first := congrArg (fun x : G.Dart => x.fst) reverse
    have second := congrArg (fun x : G.Dart => x.snd) reverse
    have components : c = d :=
      (source_component G rotation H sub routes ⟨c,i⟩).symm.trans
        ((congrArg H.connectedComponentMk first).trans
          (target_component G rotation H sub routes ⟨d,j⟩))
    subst d
    have a : i.val = j.val + 1 := (routes c).simple.getVert_injOn
      (by simp) (by simp) (Subtype.ext first)
    have b : i.val + 1 = j.val := (routes c).simple.getVert_injOn
      (by simp) (by simp) (Subtype.ext second)
    omega

variable (choice : H.ConnectedComponent → ℕ → Bool)

def faceDart (i : Index G rotation H sub routes) : G.Dart :=
  if choice i.1 i.2.val then (dart G rotation H sub routes i).symm
  else dart G rotation H sub routes i

theorem faceDart_edge (i : Index G rotation H sub routes) :
    (faceDart G rotation H sub routes choice i).edge =
      (dart G rotation H sub routes i).edge := by
  unfold faceDart
  split_ifs <;> simp

theorem faceDart_injective : Function.Injective (faceDart G rotation H sub routes choice) := by
  intro i j same
  apply edge_injective G rotation H sub routes
  have edges := congrArg SimpleGraph.Dart.edge same
  simpa only [faceDart_edge] using edges

theorem faceDart_selected (i : Index G rotation H sub routes) :
    H.Adj (faceDart G rotation H sub routes choice i).fst
      (faceDart G rotation H sub routes choice i).snd := by
  unfold faceDart
  split_ifs
  · exact (selected G rotation H sub routes i).symm
  · exact selected G rotation H sub routes i

theorem all_charts
    (sphere : SphericalSixStarSupply.Sphere G rotation)
    (noTriangle : ∀ v a b, H.Adj v a → H.Adj v b → ¬ G.Adj a b) :
    ∃ root : OrbitFace rotation.toRotationSystem → G.Dart,
      (∀ f, dartOrbitFace rotation.toRotationSystem (root f) = f) ∧
      ∀ i, root (dartOrbitFace rotation.toRotationSystem
        (faceDart G rotation H sub routes choice i)) =
          faceDart G rotation H sub routes choice i :=
  SelectedFaceCharts.supplied_roots G rotation sphere H noTriangle _
    (faceDart_injective G rotation H sub routes choice)
    (faceDart_selected G rotation H sub routes choice)

def cell (i : Index G rotation H sub routes) : OrbitFace rotation.toRotationSystem :=
  dartOrbitFace rotation.toRotationSystem (faceDart G rotation H sub routes choice i)

end
end FourColor.NativeRouteEdges
