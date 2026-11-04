import MettapediaFourColor.NativeRefinementOldVertices
import MettapediaFourColor.NativeCorridorFlanks
import MettapediaFourColor.TriangularRefinementCorridorSites

/-!
# Four distinct corners around every native coarse edge

In a simple degree-five/six triangulation the two incident triangles have
different opposite vertices. Their four vertices therefore supply the
exact boundary-star hypotheses of every refined corridor site.
-/

namespace FourColor.NativeTriangularCharts

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence TriangularRefinementCoordinates
open EulerianSphere SphericalParitySelection NativeCorridorFlanks

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)

include sphere

theorem opposite_thirds_distinct
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6) (d : G.Dart) :
    third G rotation d ≠ third G rotation d.symm := by
  have step (n : ℕ) [NeZero n] (arity : G.degree d.fst = n)
      (allowed : n = 5 ∨ n = 6) : third G rotation d ≠ third G rotation d.symm := by
    have atZero : FanHoleStar.spoke rotation.toRotationSystem d (0 : Fin n) = d := by
      simp [FanHoleStar.spoke]
    have left := third_spoke G rotation sphere d arity allowed (0 : Fin n)
    rw [atZero] at left
    have right : third G rotation d.symm = (neighbour G rotation d (1 : Fin n)).val := by
      change (rotation.toRotationSystem.rho d).snd = _
      have turn := FanHoleStar.rotate rotation.toRotationSystem d
        (ofSimple rotation sphere)
        (by rw [EulerianSimpleColouring.degree]; exact arity) allowed (0 : Fin n)
      rw [atZero] at turn
      simpa [neighbour, FanHoleStar.neighbour, FanHoleStar.reverse] using
        congrArg (fun e : G.Dart => e.snd) turn
    rw [left, right]
    intro same
    have indices := neighbour_injective G rotation sphere d arity allowed (Subtype.ext same)
    rcases allowed with rfl | rfl
    · have value := congrArg Fin.val indices
      norm_num [Fin.neg_def] at value
    · have value := congrArg Fin.val indices
      norm_num [Fin.neg_def] at value
  rcases degrees d.fst with five | six
  · exact step 5 five (Or.inl rfl)
  · exact step 6 six (Or.inr rfl)

variable (root : OrbitFace rotation.toRotationSystem → G.Dart)
  (root_face : ∀ f, dartOrbitFace rotation.toRotationSystem (root f) = f)

theorem edge_corners_reading (f : OrbitFace rotation.toRotationSystem) (s : Fin 3) :
    edgeCorners (labels rotation.toRotationSystem (ofSimple rotation sphere) root root_face) f s =
      ![(chart rotation.toRotationSystem (ofSimple rotation sphere) root root_face (f,s)).fst,
        (chart rotation.toRotationSystem (ofSimple rotation sphere) root root_face (f,s)).snd,
        third G rotation (chart rotation.toRotationSystem
          (ofSimple rotation sphere) root root_face (f,s)),
        third G rotation (chart rotation.toRotationSystem
          (ofSimple rotation sphere) root root_face (f,s)).symm] := by
  let R := rotation.toRotationSystem
  let geom := ofSimple rotation sphere
  have target (q : OrbitFace R × Fin 3) :
      R.vertOf (chart R geom root root_face (q.1,q.2+1)) =
        R.vertOf (R.alpha (chart R geom root root_face q)) := by
    rw [chart_rotate, R.vert_phi_eq_vert_alpha]
  have opposite (q : OrbitFace R × Fin 3) :
      R.vertOf (chart R geom root root_face (q.1,q.2+2)) =
        R.vertOf (R.alpha (R.phi (chart R geom root root_face q))) := by
    rw [show q.2+2 = (q.2+1)+1 by omega, target (q.1,q.2+1),
      chart_rotate R geom root root_face q]
  funext i
  fin_cases i
  · rfl
  · exact target (f,s)
  · exact opposite (f,s)
  · change R.vertOf (chart R geom root root_face
      ((mate R geom root root_face (f,s)).1,(mate R geom root root_face (f,s)).2+2)) = _
    rw [opposite, chart_mate]
    rfl

theorem edge_corners_injective
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (f : OrbitFace rotation.toRotationSystem) (s : Fin 3) :
    Function.Injective
      (edgeCorners (labels rotation.toRotationSystem
        (ofSimple rotation sphere) root root_face) f s) := by
  rw [edge_corners_reading G rotation sphere root root_face]
  let d := chart rotation.toRotationSystem (ofSimple rotation sphere) root root_face (f,s)
  let R := rotation.toRotationSystem
  have target (e : G.Dart) : (R.phi e).fst = e.snd := R.vert_phi_eq_vert_alpha e
  have third_source (e : G.Dart) : e.fst ≠ third G rotation e := by
    have closing := congrArg (fun e : G.Dart => e.fst)
      (EulerianDartGeometry.triangular R (ofSimple rotation sphere) e)
    rw [target] at closing
    have unequal := (R.phi (R.phi e)).adj.ne
    rw [target, closing] at unequal
    exact unequal.symm
  have a : d.fst ≠ d.snd := d.adj.ne
  have b : d.snd ≠ third G rotation d := by
    have unequal := (R.phi d).adj.ne
    rwa [target] at unequal
  have c := third_source d
  have b' : d.fst ≠ third G rotation d.symm := by
    have unequal := (R.phi d.symm).adj.ne
    rwa [target] at unequal
  have c' : d.snd ≠ third G rotation d.symm := third_source d.symm
  have opposite := opposite_thirds_distinct G rotation sphere degrees d
  change Function.Injective ![d.fst, d.snd, third G rotation d, third G rotation d.symm]
  intro i j same
  fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] at same
  all_goals first
    | rfl
    | exact False.elim (a same)
    | exact False.elim (a same.symm)
    | exact False.elim (b same)
    | exact False.elim (b same.symm)
    | exact False.elim (c same)
    | exact False.elim (c same.symm)
    | exact False.elim (b' same)
    | exact False.elim (b' same.symm)
    | exact False.elim (c' same)
    | exact False.elim (c' same.symm)
    | exact False.elim (opposite same)
    | exact False.elim (opposite same.symm)

end
end FourColor.NativeTriangularCharts
