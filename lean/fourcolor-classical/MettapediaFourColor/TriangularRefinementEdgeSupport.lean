import MettapediaFourColor.TriangularRefinementSeparation

/-!
# Every fine edge lies in one coarse triangular face

Positive barycentric readings at either end of a fine edge occur among
the three labels of one actual coarse face. This retains the local link
geometry that coordinate distance bounds alone cannot detect at turns.
-/

namespace FourColor.TriangularRefinementCoordinates

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C V : Type} [Fintype C] [DecidableEq C] [DecidableEq V]
  {A : TriangularRefinement.Coarse C} {k : ℕ} [NeZero k]

omit [Fintype C] [DecidableEq C] [NeZero k] in
theorem reading_positive_corner (L : Labels (V := V) A)
    (d : TriangularRefinement.Dart C k) (v : V)
    (positive : 0 < reading L d v) : ∃ s : Fin 3, L.vertex (d.1, s) = v := by
  by_contra absent
  push Not at absent
  simp [reading, localReading, weight, absent] at positive

theorem adjacent_readings_supported (L : Labels (V := V) A)
    (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided
      (TriangularRefinement.map (k := k) A))
    {u v : OrbitFace (TriangularRefinement.map (k := k) A)}
    (adjacent : (rotationPrimalGraph (CubicDualGeometry.dual
      (TriangularRefinement.map (k := k) A) two)).Adj u v) :
    ∃ c : C, ∀ a : V, 0 < faceReading L u a ∨ 0 < faceReading L v a →
      ∃ s : Fin 3, L.vertex (c, s) = a := by
  obtain ⟨d, rfl, rfl⟩ := adjacent
  refine ⟨d.1, ?_⟩
  intro a positive
  change 0 < faceReading L (dartOrbitFace (TriangularRefinement.map (k := k) A) d) a ∨
    0 < faceReading L (dartOrbitFace (TriangularRefinement.map (k := k) A)
      ((TriangularRefinement.map (k := k) A).alpha d)) a at positive
  rw [dartOrbitFace_alpha_eq_dartOrbitFace_rho] at positive
  rcases positive with first | second
  · exact reading_positive_corner L d a first
  · exact reading_positive_corner L ((TriangularRefinement.map (k := k) A).rho d) a second

end
end FourColor.TriangularRefinementCoordinates
