import MettapediaFourColor.NativeFivePortInterfaces
import MettapediaFourColor.ExactFiveTerminalPeeling

/-!
# A five-vertex native shore supplies a complete ordered pentagon

The actual simple boundary has length five. Its vertices and the five
original crossing darts are both bijective with the whole original shore.
These are geometric equivalences, independent of every colouring.
-/
namespace FourColor.NativePentagonBoundary

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationCutDartDecomposition L0NativeMinimumPerimeter NativeTriangularDual
open NativeShoreGraphPatch PlanePatchCurvature

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

local notation "R" => rotation.toRotationSystem
local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (NativeFiveSixDual.low degrees)
local instance dualAdj : DecidableRel (H).Adj := NativeFivePortRoles.dualAdj rotation sphere

variable (cut : ExactSizedCyclicEdgeCut (graph rotation sphere) 5)
  (boundary : BoundaryCycle (data rotation sphere (NativeFiveSixDual.low degrees))
    {f | cut.side f}) (small : Nat.card {f // cut.side f} = 5)

private theorem shore_fintype :
    GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
      (fun f : OrbitFace R => f ∈ ({f | cut.side f} : Set _)) =
    (inferInstance : Fintype ({f | cut.side f} : Set (OrbitFace R))) := Subsingleton.elim _ _

include small in
theorem length_five : boundary.walk.length = 5 := by
  obtain ⟨patch,_,ports⟩ := NativeFiveShorePatch.patch_geometry_of_unique
    rotation sphere degrees cut (ExactFivePeeling.port_unique rotation sphere degrees cut) boundary
  have outer := graph_outer_length D _ boundary
  rw [shore_fintype rotation sphere cut] at outer
  have count := patch.outer_length
  rw [outer,ports] at count
  have partition := ExactFivePeeling.interior_count rotation sphere degrees cut boundary
  rw [small] at partition
  omega

def vertex : Fin 5 → {f // cut.side f} :=
  NativeCycleCoordinates.vertex boundary.walk
    (length_five rotation sphere degrees cut boundary small)

theorem vertices_bijective :
    Function.Bijective (vertex rotation sphere degrees cut boundary small) := by
  have injective := NativeCycleCoordinates.injective boundary.walk
    (length_five rotation sphere degrees cut boundary small) boundary.cycle
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨injective,?_⟩
  change 5 = Fintype.card {f // cut.side f}
  rw [← Nat.card_eq_fintype_card,small]

def vertices : Fin 5 ≃ {f // cut.side f} :=
  Equiv.ofBijective _ (vertices_bijective rotation sphere degrees cut boundary small)

def portBase (p : BoundaryDart (D).toRotationSystem cut.side) : {f // cut.side f} :=
  ⟨p.val.val.fst,p.val.property⟩

include sphere degrees small in
theorem portBase_bijective : Function.Bijective (portBase rotation sphere degrees cut) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro p q same
    exact ExactFivePeeling.port_unique rotation sphere degrees cut (congrArg Subtype.val same)
  · simp only [← Nat.card_eq_fintype_card,small,
      NativeFiveShorePatch.port_count rotation sphere degrees cut]

def portVertices : BoundaryDart (D).toRotationSystem cut.side ≃ {f // cut.side f} :=
  Equiv.ofBijective _ (portBase_bijective rotation sphere degrees cut small)

def order : Fin 5 ≃ BoundaryDart (D).toRotationSystem cut.side :=
  (vertices rotation sphere degrees cut boundary small).trans
    (portVertices rotation sphere degrees cut small).symm

theorem order_at (i : Fin 5) :
    (order rotation sphere degrees cut boundary small i).val.val.fst =
      (vertices rotation sphere degrees cut boundary small i).val := by
  have same := (portVertices rotation sphere degrees cut small).apply_symm_apply
    (vertices rotation sphere degrees cut boundary small i)
  exact congrArg Subtype.val same

theorem adjacent (i : Fin 5) :
    (H).Adj (vertices rotation sphere degrees cut boundary small i).val
      (vertices rotation sphere degrees cut boundary small (i+1)).val :=
  NativeCycleCoordinates.adjacent boundary.walk
    (length_five rotation sphere degrees cut boundary small) i

end
end FourColor.NativePentagonBoundary
