import MettapediaFourColor.AffinePolygonSupply
import MettapediaFourColor.RefinedCylinderFanReduction

/-!
# Independent cylinder length and affine frequency

Four geometrically supplied cap fans colour every coarse six-column
cylinder. The affine law then supplies joint polygonal reductions for
every positive frequency, without a divisibility restriction. Cylinder
length and frequency vary independently.
-/
namespace FourColor.CylinderAffinePolygonSupply
open Mettapedia.GraphTheory.FourColor EulerianSphere
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open NativeTriangularCharts PolygonHoleBatch
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable (length : ℕ)
local notation "G" => FiniteCylinder.graph length
local notation "rot" => FiniteCylinder.rotation length
local notation "sph" => FiniteCylinder.sphere length

def root (f : OrbitFace (rot).toRotationSystem) : (G).Dart :=
  Classical.choose (exists_dartOrbitFace_eq (rot).toRotationSystem f)

theorem root_face (f : OrbitFace (rot).toRotationSystem) :
    dartOrbitFace (rot).toRotationSystem (root length f) = f :=
  Classical.choose_spec (exists_dartOrbitFace_eq (rot).toRotationSystem f)

abbrev Vertex (k : ℕ) [NeZero k] := OrbitFace (TriangularRefinement.map (k := k)
  (coarse (rot).toRotationSystem (ofSimple rot sph) (root length) (root_face length)))

abbrev fine (k : ℕ) [NeZero k] := AffinePolygonSupply.fine (k := k)
  G rot sph (root length) (root_face length) (RefinedCylinderFanReduction.degrees length)

theorem geometry (k : ℕ) [NeZero k] : Geometry (fine length k) :=
  refined_geometry (rot).toRotationSystem (ofSimple rot sph) (root length) (root_face length)
    (nativeShort G rot (RefinedCylinderFanReduction.degrees length))

theorem has_five : ∃ v, (G).degree v = 5 := by
  refine ⟨.inl (0,0), ?_⟩
  change (rotationPrimalGraph (FiniteCylinder.system length)).degree (.inl (0,0)) = 5
  rw [← SimpleSphericalBacking.degree (FiniteCylinder.system length)
    (CylinderDarts.simple length FiniteCylinder.cycle 0
      FiniteCylinder.no_fixed FiniteCylinder.no_two)]
  unfold FiniteCylinder.system
  rw [CylinderDarts.row_degree]
  simp

theorem reduction (k : ℕ) [NeZero k] :
    ∃ (n : ℕ) (hubs : Fin n → Vertex length k)
      (admitted : Admissible (fine length k) hubs)
      (p : Program (fine length k) (geometry length k) hubs),
      p.output.Cancel ∧ 0 < n ∧
      Fintype.card p.output.rotation.D + 6*n = Fintype.card (fine length k).D ∧
      Fintype.card p.output.rotation.D < Fintype.card (fine length k).D :=
  AffinePolygonSupply.strict_supply G rot sph (root length) (root_face length)
    (RefinedCylinderFanReduction.degrees length) (FiniteCylinder.four_colourable length)
    (has_five length)

theorem vertices_lower_bound (k : ℕ) [NeZero k] :
    6*length+14 ≤ Fintype.card (Vertex length k) := by
  rw [← FiniteCylinder.vertices]
  exact Fintype.card_le_of_injective _ (originalVertex_injective (k := k)
    (rot).toRotationSystem (ofSimple rot sph) (root length) (root_face length))

end
end FourColor.CylinderAffinePolygonSupply
