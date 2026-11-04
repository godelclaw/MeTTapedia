import MettapediaFourColor.SphericalParityRoutes
import MettapediaFourColor.NativeCoarseTriangulation

/-!
# Compatible chart roots for a geometrically selected edge set

The minimum-parity selection never uses two edges of one triangle. Hence
choosing either incident oriented face for each selected edge gives distinct
cells. Those choices extend to roots of all actual triangular faces, with
every selected edge in side position zero and no reflected cell.
-/

namespace FourColor.SelectedFaceCharts

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence NativeTriangularCharts

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (H : SimpleGraph V)
  (noTriangle : ∀ v a b, H.Adj v a → H.Adj v b → ¬ G.Adj a b)

include sphere noTriangle

theorem not_two_selected (d : G.Dart) (selected : H.Adj d.fst d.snd) :
    ¬ H.Adj (rotation.toRotationSystem.phi d).fst
      (rotation.toRotationSystem.phi d).snd := by
  let R := rotation.toRotationSystem
  intro next
  have source (e : G.Dart) : (R.phi e).fst = e.snd :=
    R.vert_phi_eq_vert_alpha e
  have cube := EulerianDartGeometry.triangular R (EulerianSphere.ofSimple rotation sphere) d
  have last : (R.phi (R.phi d)).snd = d.fst := by
    have eq := congrArg (fun x : G.Dart => x.fst) cube
    rwa [source] at eq
  have closing := (R.phi (R.phi d)).adj
  rw [source, last] at closing
  have second : H.Adj d.snd (R.phi d).snd := by
    change H.Adj (R.phi d).fst (R.phi d).snd at next
    simpa only [source] using next
  exact noTriangle d.snd d.fst (R.phi d).snd selected.symm second closing.symm

theorem same_face_selected_eq {d e : G.Dart}
    (hd : H.Adj d.fst d.snd) (he : H.Adj e.fst e.snd)
    (same : dartOrbitFace rotation.toRotationSystem d =
      dartOrbitFace rotation.toRotationSystem e) : d = e := by
  let R := rotation.toRotationSystem
  let root (f : OrbitFace R) := Classical.choose (exists_dartOrbitFace_eq R f)
  have root_face (f) : dartOrbitFace R (root f) = f :=
    Classical.choose_spec (exists_dartOrbitFace_eq R f)
  let geometry := EulerianSphere.ofSimple rotation sphere
  obtain ⟨⟨f, i⟩, rfl⟩ := (chart R geometry root root_face).surjective d
  obtain ⟨⟨g, j⟩, rfl⟩ := (chart R geometry root root_face).surjective e
  change dartOrbitFace R (chart R geometry root root_face (f, i)) =
    dartOrbitFace R (chart R geometry root root_face (g, j)) at same
  rw [chart_face, chart_face] at same
  change f = g at same
  subst g
  by_cases ij : i = j
  · subst j
    rfl
  have adjacent : ∀ i j : Fin 3, i ≠ j → j = i + 1 ∨ i = j + 1 := by decide
  rcases adjacent i j ij with next | previous
  · subst j
    change H.Adj (R.vertOf (chart R geometry root root_face (f, i + 1)))
      (R.vertOf (R.alpha (chart R geometry root root_face (f, i + 1)))) at he
    rw [chart_rotate R geometry root root_face (f, i)] at he
    exact (not_two_selected G rotation sphere H noTriangle _ hd he).elim
  · subst i
    change H.Adj (R.vertOf (chart R geometry root root_face (f, j + 1)))
      (R.vertOf (R.alpha (chart R geometry root root_face (f, j + 1)))) at hd
    rw [chart_rotate R geometry root root_face (f, j)] at hd
    exact (not_two_selected G rotation sphere H noTriangle _ he hd).elim

theorem selected_faces_injective {I : Type*} (d : I → G.Dart)
    (distinct : Function.Injective d) (selected : ∀ i, H.Adj (d i).fst (d i).snd) :
    Function.Injective (fun i => dartOrbitFace rotation.toRotationSystem (d i)) := by
  intro i j same
  exact distinct (same_face_selected_eq G rotation sphere H noTriangle
    (selected i) (selected j) same)

theorem supplied_roots {I : Type*} (d : I → G.Dart)
    (distinct : Function.Injective d) (selected : ∀ i, H.Adj (d i).fst (d i).snd) :
    ∃ root : OrbitFace rotation.toRotationSystem → G.Dart,
      (∀ f, dartOrbitFace rotation.toRotationSystem (root f) = f) ∧
      ∀ i, root (dartOrbitFace rotation.toRotationSystem (d i)) = d i := by
  classical
  let R := rotation.toRotationSystem
  let root (f : OrbitFace R) :=
    if h : ∃ i, dartOrbitFace R (d i) = f then d (Classical.choose h)
    else Classical.choose (exists_dartOrbitFace_eq R f)
  refine ⟨root, ?_, ?_⟩
  · intro f
    dsimp [root]
    split_ifs with h
    · exact Classical.choose_spec h
    · exact Classical.choose_spec (exists_dartOrbitFace_eq R f)
  · intro i
    have present : ∃ j, dartOrbitFace R (d j) = dartOrbitFace R (d i) := ⟨i, rfl⟩
    dsimp [root]
    rw [dite_eq_left present]
    exact congrArg d (selected_faces_injective G rotation sphere H noTriangle
      d distinct selected (Classical.choose_spec present))

end
end FourColor.SelectedFaceCharts
