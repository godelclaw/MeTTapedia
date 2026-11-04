import MettapediaFourColor.NativeTriangularCharts

/-!
# The coarse refinement constructor supplied by a native sphere

The cells, edge mates and cyclic corner labels are extracted from the
original triangular faces. No abstract gluing or successful reduction is
assumed. Each chosen root merely rotates its existing oriented face.
-/

namespace FourColor.NativeTriangularCharts

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence EulerianSphere Equiv Equiv.Perm

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R)
  (root : OrbitFace R → R.D) (root_face : ∀ f, dartOrbitFace R (root f) = f)

include geometry root_face

theorem side_target (f : OrbitFace R) (i : Fin 3) :
    R.vertOf (R.alpha (side R root f i)) = R.vertOf (side R root f (i + 1)) := by
  rw [side_rotate R geometry root root_face]
  exact (R.vert_phi_eq_vert_alpha _).symm

theorem side_vertices_injective (f : OrbitFace R) :
    Function.Injective (fun i : Fin 3 => R.vertOf (side R root f i)) := by
  have consecutive (i : Fin 3) :
      R.vertOf (side R root f i) ≠ R.vertOf (side R root f (i + 1)) := by
    rw [← side_target R geometry root root_face]
    exact R.no_self_loops _
  intro i j same
  have a := consecutive 0
  have b := consecutive 1
  have c := consecutive 2
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact False.elim (a same)
    | exact False.elim (a same.symm)
    | exact False.elim (b same)
    | exact False.elim (b same.symm)
    | exact False.elim (c same)
    | exact False.elim (c same.symm)

def mate : Equiv.Perm (OrbitFace R × Fin 3) :=
  (chart R geometry root root_face).trans
    (R.alpha.trans (chart R geometry root root_face).symm)

@[simp] theorem chart_mate (q : OrbitFace R × Fin 3) :
    chart R geometry root root_face (mate R geometry root root_face q) =
      R.alpha (chart R geometry root root_face q) := by
  simp [mate]

theorem mate_involutive (q : OrbitFace R × Fin 3) :
    mate R geometry root root_face (mate R geometry root root_face q) = q := by
  apply (chart R geometry root root_face).injective
  rw [chart_mate, chart_mate, R.alpha_involutive]

theorem mate_separate (q : OrbitFace R × Fin 3) :
    (mate R geometry root root_face q).1 ≠ q.1 := by
  intro same
  let p := mate R geometry root root_face q
  have first : R.vertOf (side R root p.1 p.2) =
      R.vertOf (side R root q.1 (q.2 + 1)) := by
    change R.vertOf (chart R geometry root root_face (mate R geometry root root_face q)) = _
    rw [chart_mate]
    exact side_target R geometry root root_face q.1 q.2
  have second : R.vertOf (side R root p.1 (p.2 + 1)) =
      R.vertOf (side R root q.1 q.2) := by
    rw [← side_target R geometry root root_face]
    change R.vertOf (R.alpha (chart R geometry root root_face
      (mate R geometry root root_face q))) = _
    rw [chart_mate, R.alpha_involutive]
    rfl
  change p.1 = q.1 at same
  rw [same] at first second
  have h := side_vertices_injective R geometry root root_face q.1 first
  have h' := side_vertices_injective R geometry root root_face q.1 second
  have impossible : q.2 + 1 + 1 = q.2 := by rw [← h]; exact h'
  have no : ∀ i : Fin 3, i + 1 + 1 ≠ i := by decide
  exact no q.2 impossible

def coarse : TriangularRefinement.Coarse (OrbitFace R) where
  mate := mate R geometry root root_face
  involutive := mate_involutive R geometry root root_face
  separate := mate_separate R geometry root root_face
  outer := dartOrbitFace R R.outer

def labels : TriangularRefinementCoordinates.Labels (V := V)
    (coarse R geometry root root_face) where
  vertex q := R.vertOf (chart R geometry root root_face q)
  mate_start q := by
    change R.vertOf (chart R geometry root root_face (mate R geometry root root_face q)) = _
    rw [chart_mate, chart_rotate]
    exact (R.vert_phi_eq_vert_alpha _).symm

theorem labels_injective (f : OrbitFace R) :
    Function.Injective (fun i => (labels R geometry root root_face).vertex (f, i)) :=
  side_vertices_injective R geometry root root_face f

theorem coarse_phi (q : OrbitFace R × Fin 3) :
    chart R geometry root root_face
        (TriangularRefinementFaces.coarsePhi (coarse R geometry root root_face) q) =
      R.rho (chart R geometry root root_face q) := by
  change chart R geometry root root_face
    ((mate R geometry root root_face q).1, (mate R geometry root root_face q).2 + 1) = _
  rw [chart_rotate, chart_mate, RotationSystem.phi_apply, R.alpha_involutive]

end
end FourColor.NativeTriangularCharts
