import MettapediaFourColor.NativeRefinementSimplicity
import MettapediaFourColor.NativeAffineColouring
import MettapediaFourColor.PolygonColourNormalForm

/-!
# Joint polygon supply from a native affine colouring

An independently supplied coarse colouring gives a coordinate colouring
on every positive-frequency refinement. Saturating its fourth class and
triangulating its pentagonal and hexagonal holes produces a smaller even
sphere. The input refinement itself is not refined again.
-/
namespace FourColor.AffinePolygonSupply
open Mettapedia.GraphTheory.FourColor EulerianSphere SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open NativeTriangularCharts PolygonHoleBatch
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (root : OrbitFace rotation.toRotationSystem → G.Dart)
  (root_face : ∀ f, dartOrbitFace rotation.toRotationSystem (root f) = f)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  {k : ℕ} [NeZero k]

abbrev fine := refinement (k := k) rotation.toRotationSystem (ofSimple rotation sphere)
  root root_face (nativeShort G rotation degrees)

theorem supply (coloured : G.Colorable 4) :
    ∃ (n : ℕ) (hubs : Fin n → OrbitFace (TriangularRefinement.map (k := k)
      (coarse rotation.toRotationSystem (ofSimple rotation sphere) root root_face)))
      (admitted : Admissible (fine (k := k) G rotation sphere root root_face degrees) hubs)
      (p : Program (fine (k := k) G rotation sphere root root_face degrees)
        (refined_geometry _ _ _ _ _) hubs), p.output.Cancel := by
  apply PolygonColourNormalForm.supplied _ (refined_geometry _ _ _ _ _)
    (refined_degrees _ _ _ _ _) (refined_simple G rotation sphere root root_face degrees)
  apply affine_colourable
  simpa only [EulerianSimpleColouring.primal] using coloured

theorem complete_reconstruction (coloured : G.Colorable 4)
    (odd : ∃ v, G.degree v = 5) :
    ∃ (n : ℕ) (hubs : Fin n → OrbitFace (TriangularRefinement.map (k := k)
      (coarse rotation.toRotationSystem (ofSimple rotation sphere) root root_face)))
      (admitted : Admissible (fine (k := k) G rotation sphere root root_face degrees) hubs)
      (p : Program (fine (k := k) G rotation sphere root root_face degrees)
        (refined_geometry _ _ _ _ _) hubs),
    ∃ C : (rotationPrimalGraph p.output.rotation).Coloring (Fin 3),
    ∃ original : (rotationPrimalGraph (fine (k := k) G rotation sphere root root_face degrees)).Coloring (Fin 4),
      p.output.Cancel ∧ 0 < n ∧
      Fintype.card p.output.rotation.D + 6*n =
        Fintype.card (fine (k := k) G rotation sphere root root_face degrees).D ∧
      Fintype.card p.output.rotation.D <
        Fintype.card (fine (k := k) G rotation sphere root root_face degrees).D ∧
      (∀ x : p.output.Vertex, original (p.output.retained x).val = (C x).castSucc) ∧
      ∀ i, original (hubs i) = 3 := by
  obtain ⟨n,hubs,admitted,p,cancel⟩ :=
    supply (k := k) G rotation sphere root root_face degrees coloured
  have nonempty : 0 < n := by
    apply PolygonColourNormalForm.nonempty_of_odd _ _ p cancel
    obtain ⟨v,five⟩ := odd
    refine ⟨originalVertex (k := k) rotation.toRotationSystem
      (ofSimple rotation sphere) root root_face v, ?_⟩
    rw [originalVertex_degree, EulerianSimpleColouring.degree, five]
    decide
  have even : EvenDegrees p.output.rotation := by
    intro x
    apply Nat.even_iff.mpr
    rw [p.output.parity]
    exact cancel _ (p.output.retained x).property
  obtain ⟨C⟩ := EulerianColouring.three_colourable _ p.output.geometry even
  exact ⟨n,hubs,admitted,p,C,p.output.reconstruct admitted C,cancel,nonempty,
    p.output.darts,p.output.strict_darts nonempty,
    p.output.reconstruct_kept admitted C,p.output.reconstruct_removed admitted C⟩

theorem strict_supply (coloured : G.Colorable 4) (odd : ∃ v, G.degree v = 5) :
    ∃ (n : ℕ) (hubs : Fin n → OrbitFace (TriangularRefinement.map (k := k)
      (coarse rotation.toRotationSystem (ofSimple rotation sphere) root root_face)))
      (admitted : Admissible (fine (k := k) G rotation sphere root root_face degrees) hubs)
      (p : Program (fine (k := k) G rotation sphere root root_face degrees)
        (refined_geometry _ _ _ _ _) hubs),
      p.output.Cancel ∧ 0 < n ∧
      Fintype.card p.output.rotation.D + 6*n =
        Fintype.card (fine (k := k) G rotation sphere root root_face degrees).D ∧
      Fintype.card p.output.rotation.D <
        Fintype.card (fine (k := k) G rotation sphere root root_face degrees).D := by
  obtain ⟨n,hubs,admitted,p,C,original,cancel,nonempty,count,strict,_⟩ :=
    complete_reconstruction (k := k) G rotation sphere root root_face degrees coloured odd
  exact ⟨n,hubs,admitted,p,cancel,nonempty,count,strict⟩

end
end FourColor.AffinePolygonSupply
