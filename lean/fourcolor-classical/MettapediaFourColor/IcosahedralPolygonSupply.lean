import MettapediaFourColor.AffinePolygonSupply
import MettapediaFourColor.RefinementBoundaryGrowth
import MettapediaFourColor.AntiprismColouring

/-!
# Polygonal-hole reductions of every icosahedral frequency

The coarse twelve-vertex sphere is coloured by the uniform antiprism
operation. Affine interpolation and polygonal normalization supply joint
reductions at every positive frequency, including frequencies two, three
and five. No further refinement of the input is performed.
-/
namespace FourColor.IcosahedralPolygonSupply
open Mettapedia.GraphTheory.FourColor EulerianSphere
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open NativeTriangularCharts PolygonHoleBatch
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

abbrev G := FiniteAntiprism.graph 0
abbrev rotation := FiniteAntiprism.rotation 0
abbrev sphere := FiniteAntiprism.sphere 0

theorem all_five (v : AntiprismDarts.Vertex (Fin 5)) : G.degree v = 5 := by
  change (rotationPrimalGraph (FiniteAntiprism.system 0)).degree v = 5
  rw [← SimpleSphericalBacking.degree (FiniteAntiprism.system 0)
    (AntiprismDarts.simple (FiniteAntiprism.cycle 0) 0
      (FiniteAntiprism.no_fixed 0) (FiniteAntiprism.no_two 0))]
  rcases v with ⟨b,i⟩ | b
  · cases b
    · exact AntiprismDarts.degree_top _ _ _ _
    · exact AntiprismDarts.degree_bottom _ _ _ _
  · cases b
    · exact AntiprismDarts.degree_north _ _ _
    · exact AntiprismDarts.degree_south _ _ _

theorem degrees (v : AntiprismDarts.Vertex (Fin 5)) : G.degree v = 5 ∨ G.degree v = 6 :=
  Or.inl (all_five v)

def root (f : OrbitFace rotation.toRotationSystem) : G.Dart :=
  Classical.choose (exists_dartOrbitFace_eq rotation.toRotationSystem f)

theorem root_face (f : OrbitFace rotation.toRotationSystem) :
    dartOrbitFace rotation.toRotationSystem (root f) = f :=
  Classical.choose_spec (exists_dartOrbitFace_eq rotation.toRotationSystem f)

abbrev Vertex (k : ℕ) [NeZero k] := OrbitFace (TriangularRefinement.map (k := k)
  (coarse rotation.toRotationSystem (ofSimple rotation sphere) root root_face))

abbrev fine (k : ℕ) [NeZero k] :=
  AffinePolygonSupply.fine (k := k) G rotation sphere root root_face degrees

theorem geometry (k : ℕ) [NeZero k] : Geometry (fine k) :=
  refined_geometry rotation.toRotationSystem (ofSimple rotation sphere) root root_face
    (nativeShort G rotation degrees)

theorem reduction (k : ℕ) [NeZero k] :
    ∃ (n : ℕ) (hubs : Fin n → Vertex k) (admitted : Admissible (fine k) hubs)
      (p : Program (fine k) (geometry k) hubs),
      p.output.Cancel ∧ 0 < n ∧
      Fintype.card p.output.rotation.D + 6*n = Fintype.card (fine k).D ∧
      Fintype.card p.output.rotation.D < Fintype.card (fine k).D :=
  AffinePolygonSupply.strict_supply G rotation sphere root root_face degrees
    FiniteAntiprism.icosahedron_four_colourable ⟨.inr false,all_five _⟩

theorem unbounded (bound : ℕ) :
    bound < Fintype.card (Vertex (bound+1)) := by
  let d : G.Dart := ⟨(.inr false,.inl (false,0)), by
    exact ⟨((0 : Fin 12),(0 : Fin 5)),rfl,rfl⟩⟩
  have lower := frequency_le_vertices (k := bound+1) rotation.toRotationSystem
    (ofSimple rotation sphere) root root_face (dartOrbitFace rotation.toRotationSystem d)
  change bound+1 ≤ Fintype.card (Vertex (bound+1)) at lower
  omega

end
end FourColor.IcosahedralPolygonSupply
