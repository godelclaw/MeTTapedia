import MettapediaFourColor.NativeRefinementSimplicity

/-! # Unboundedly many actual vertices along a refined coarse edge -/
namespace FourColor.NativeTriangularCharts
open Mettapedia.GraphTheory.FourColor EulerianSphere
open TriangularRefinementCoordinates TriangularCellSubdivision
open GoertzelV24FaceOrbitIncidence
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R)
  (root : OrbitFace R → R.D) (root_face : ∀ f, dartOrbitFace R (root f) = f)
  {k : ℕ} [NeZero k]

theorem boundary_vertices_injective (c : OrbitFace R) (s : Fin 3) :
    Function.Injective (fun t : Fin k => dartOrbitFace
      (TriangularRefinement.map (coarse R geometry root root_face))
      (c, boundaryDart s t)) := by
  let L := labels R geometry root root_face
  have different : L.vertex (c, s) ≠ L.vertex (c, s+1) := by
    intro same
    have eq := labels_injective R geometry root root_face c same
    exact (by decide +kernel : ∀ i : Fin 3, i ≠ i+1) s eq
  intro t u same
  have read := congrArg (fun z => faceReading L z (L.vertex (c, s+1))) same
  change localReading (fun i => L.vertex (c, i)) (boundaryDart s t) _ =
    localReading (fun i => L.vertex (c, i)) (boundaryDart s u) _ at read
  rw [local_boundary, local_boundary] at read
  have exactValue : t.val = u.val := by
    simpa only [weight, if_neg different, ite_true, mul_zero, zero_add, mul_one] using read
  exact Fin.ext exactValue

theorem frequency_le_vertices (c : OrbitFace R) :
    k ≤ Fintype.card (OrbitFace
      (TriangularRefinement.map (k := k) (coarse R geometry root root_face))) := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _
    (boundary_vertices_injective (k := k) R geometry root root_face c 0)

end
end FourColor.NativeTriangularCharts
