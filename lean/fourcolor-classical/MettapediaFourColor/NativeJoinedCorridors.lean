import MettapediaFourColor.NativeRootCorners
import MettapediaFourColor.TriangularRefinementSharedEndCorridors

/-!
# Compatible native turns supply independent refined corridors

Both incident faces of each edge are allowed. A single choice is retained
at both ends of the edge. The four possible pairs of native orientations
use the turning, common-first or common-last corridor laws.
-/

namespace FourColor.NativeTriangularCharts

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence EulerianSphere NativeCorridorFlanks
open TriangularRefinementCoordinates GoertzelV24FaceDualConnectedness

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (root : OrbitFace rotation.toRotationSystem → G.Dart)
  (root_face : ∀ f, dartOrbitFace rotation.toRotationSystem (root f) = f)

local notation "R" => rotation.toRotationSystem
local notation "geom" => ofSimple rotation sphere
local notation "coarseMap" => coarse R geom root root_face
local notation "L" => labels R geom root root_face

theorem joined_corridors
    (incoming outgoing : G.Dart) (joined : incoming.snd = outgoing.fst)
    (different : incoming.fst ≠ outgoing.snd)
    (noShortcut : ¬ G.Adj incoming.fst outgoing.snd)
    (a b : Bool)
    (safe : Separated G rotation outgoing.fst
      (endDirection G rotation incoming a) (startDirection G rotation outgoing b))
    (c d : OrbitFace R)
    (first : root c = if a then incoming.symm else incoming)
    (second : root d = if b then outgoing.symm else outgoing)
    (m : ℕ) [NeZero m]
    (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided
      (TriangularRefinement.map (k := 3 * m) coarseMap))
    (i j : Fin m) (u v : Bool) :
    corridorCentre (A := coarseMap) m c i u ≠ corridorCentre (A := coarseMap) m d j v ∧
      ¬ (rotationPrimalGraph (CubicDualGeometry.dual
        (TriangularRefinement.map (k := 3 * m) coarseMap) two)).Adj
        (corridorCentre (A := coarseMap) m c i u) (corridorCentre (A := coarseMap) m d j v) := by
  have cdist := labels_injective R geom root root_face c
  have ddist := labels_injective R geom root root_face d
  have c0 := root_corner_zero G rotation sphere root root_face c
  have c1 := root_corner_one G rotation sphere root root_face c
  have c2 := root_corner_two G rotation sphere root root_face c
  have d0 := root_corner_zero G rotation sphere root root_face d
  have d1 := root_corner_one G rotation sphere root root_face d
  have d2 := root_corner_two G rotation sphere root root_face d
  have left : incoming.fst ≠ third G rotation (root d) := by
    rw [second]
    cases b with
    | false =>
      intro eq
      apply noShortcut
      rw [eq]
      exact (third_adjacent_target G rotation outgoing).symm
    | true =>
      intro eq
      apply noShortcut
      rw [eq]
      exact third_adjacent_source G rotation sphere outgoing.symm
  have right : outgoing.snd ≠ third G rotation (root c) := by
    rw [first]
    cases a with
    | false =>
      intro eq
      apply noShortcut
      rw [eq]
      exact (third_adjacent_source G rotation sphere incoming).symm
    | true =>
      intro eq
      apply noShortcut
      rw [eq]
      exact third_adjacent_target G rotation incoming.symm
  have face_forbidden {z x y : V} (separation : Separated G rotation z x y)
      (zx : z ≠ x) (zy : z ≠ y) :
      ¬ ∃ t : OrbitFace R,
        (∃ s : Fin 3, (L).vertex (t,s) = z) ∧
        (∃ s : Fin 3, (L).vertex (t,s) = x) ∧
        (∃ s : Fin 3, (L).vertex (t,s) = y) :=
    separated_no_common_face G rotation sphere root root_face separation zx zy
  have flip {z x y : V} (s : Separated G rotation z x y) : Separated G rotation z y x := by
    refine ⟨Ne.symm s.1, ?_⟩
    rintro ⟨e, source, alternatives⟩
    exact s.2 ⟨e,source,alternatives.symm⟩
  cases a <;> cases b
  all_goals simp only [Bool.false_eq_true, ite_false, ite_true] at first second
  all_goals rw [first] at c0 c1 c2 right
  all_goals rw [second] at d0 d1 d2 left
  all_goals
    simp only [endDirection, startDirection, Bool.false_eq_true, ite_false, ite_true] at safe
  case false.false =>
    have join : (L).vertex (c,1) = (L).vertex (d,0) := c1.trans (joined.trans d0.symm)
    have apart : (L).vertex (c,0) ≠ (L).vertex (d,1) := by rwa [c0,d1]
    have cross : (L).vertex (c,0) ≠ (L).vertex (d,2) := by rwa [c0,d2]
    refine ⟨turning_centres_distinct m L c d cdist ddist join apart cross i j u v, ?_⟩
    apply turning_centres_independent m L c d cdist ddist join apart cross two
    rintro ⟨t, x, z, y⟩
    have sep : Separated G rotation ((L).vertex (c,1)) ((L).vertex (c,0)) ((L).vertex (d,2)) := by
      rwa [c1,c0,d2,joined]
    exact face_forbidden sep (cdist.ne (by decide))
      (by rw [join]; exact ddist.ne (by decide)) ⟨t,z,x,y⟩
  case false.true =>
    have join : (L).vertex (c,1) = (L).vertex (d,1) := c1.trans (joined.trans d1.symm)
    have apart : (L).vertex (c,0) ≠ (L).vertex (d,0) := by rwa [c0,d0]
    have cross : (L).vertex (c,0) ≠ (L).vertex (d,2) := by rwa [c0,d2]
    have reverseCross : (L).vertex (d,0) ≠ (L).vertex (c,2) := by rwa [d0,c2]
    refine ⟨common_last_centres_distinct m L c d cdist ddist join apart cross i j u v, ?_⟩
    apply common_last_centres_independent m L c d cdist ddist join apart cross reverseCross two
    rintro ⟨t, x, z, y⟩
    have sep : Separated G rotation ((L).vertex (c,1)) ((L).vertex (c,0)) ((L).vertex (d,0)) := by
      rwa [c1,c0,d0,joined]
    exact face_forbidden sep (cdist.ne (by decide))
      (by rw [join]; exact ddist.ne (by decide)) ⟨t,z,x,y⟩
  case true.false =>
    have join : (L).vertex (c,0) = (L).vertex (d,0) := c0.trans (joined.trans d0.symm)
    have apart : (L).vertex (c,1) ≠ (L).vertex (d,1) := by rwa [c1,d1]
    have cross : (L).vertex (c,1) ≠ (L).vertex (d,2) := by rwa [c1,d2]
    have reverseCross : (L).vertex (c,2) ≠ (L).vertex (d,1) := by rw [c2,d1]; exact Ne.symm right
    have sep : Separated G rotation ((L).vertex (c,0)) ((L).vertex (c,2)) ((L).vertex (d,2)) := by
      rw [join,d0,c2,d2]
      exact safe
    refine ⟨common_first_centres_distinct m L c d cdist ddist join apart cross reverseCross
      sep.1 i j u v, ?_⟩
    apply common_first_centres_independent m L c d cdist ddist join apart cross reverseCross two
    exact face_forbidden sep (cdist.ne (by decide))
      (by rw [join]; exact ddist.ne (by decide))
  case true.true =>
    have join : (L).vertex (d,1) = (L).vertex (c,0) := d1.trans (joined.symm.trans c0.symm)
    have apart : (L).vertex (d,0) ≠ (L).vertex (c,1) := by rw [d0,c1]; exact Ne.symm different
    have cross : (L).vertex (d,0) ≠ (L).vertex (c,2) := by rwa [d0,c2]
    have differentCentres := turning_centres_distinct m L d c ddist cdist join apart cross j i v u
    refine ⟨Ne.symm differentCentres, ?_⟩
    have independent : ¬ (rotationPrimalGraph (CubicDualGeometry.dual
        (TriangularRefinement.map (k := 3 * m) coarseMap) two)).Adj
        (corridorCentre (A := coarseMap) m d j v) (corridorCentre (A := coarseMap) m c i u) := by
      apply turning_centres_independent m L d c ddist cdist join apart cross two
      rintro ⟨t, x, z, y⟩
      have sep : Separated G rotation ((L).vertex (d,1)) ((L).vertex (d,0)) ((L).vertex (c,2)) := by
        rw [d1,d0,c2]
        exact flip safe
      exact face_forbidden sep (ddist.ne (by decide))
        (by rw [join]; exact cdist.ne (by decide)) ⟨t,z,x,y⟩
    exact fun adjacent => independent adjacent.symm

end
end FourColor.NativeTriangularCharts
