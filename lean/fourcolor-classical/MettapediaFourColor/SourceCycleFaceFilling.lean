import MettapediaFourColor.SourceExteriorFacePropagation
import Mettapedia.GraphTheory.FourColor.GoertzelV24WalkFaceParityCut

/-!
# Every source-region cycle has a filling by internal source faces

A connected original exterior fixes the binary face potential on every
face meeting it. Normalizing that value to zero gives an exact face-side
filling of any internal closed trail, supported entirely on pure region
faces. The exact original edge boundary is retained.
-/
namespace FourColor.SourceCycleFaceFilling

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24PlanarBondBoundaryOrder GoertzelV24WalkFaceParityCut

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (inside : V → Prop) (outside : (G.induce {v | ¬ inside v}).Connected)

local notation "R" => rotation.toRotationSystem

include sphere outside in
theorem exists_filling {v : V} (p : G.Walk v v) (trail : p.IsTrail)
    (supported : ∀ u, u ∈ p.support → inside u) :
    ∃ labels : OrbitFace R → F2,
      (∀ f, f ∉ orbitFacesAllOnSide R inside → labels f = 0) ∧
      (∀ d : G.Dart, labels (dartOrbitFace R d) ≠ labels (dartOrbitFace R d.symm) ↔
        ((R).edgeOf d).val ∈ p.edges) := by
  obtain ⟨labels,_,boundary⟩ :=
    exists_orbitFaceLabeling_ne_alpha_iff_mem_edges_of_isTrail rotation
      (JointWheelCarrierPlanar.face_dual_connected rotation sphere)
      sphere.connected sphere.euler p trail
  have across (d : G.Dart) (away : ¬ inside d.fst) :
      labels (dartOrbitFace R d) = labels (dartOrbitFace R d.symm) := by
    apply not_ne_iff.mp
    intro different
    have onEdge : d.edge ∈ p.edges := (boundary d).mp different
    exact away (supported d.fst (p.fst_mem_support_of_mem_edges onEdge))
  obtain ⟨u⟩ := outside.nonempty
  obtain ⟨d,base⟩ := EulerianSphere.vertex_surjective R
    (EulerianSphere.ofSimple rotation sphere) u.val
  let exteriorFace := dartOrbitFace R d
  have notPure : exteriorFace ∉ orbitFacesAllOnSide R inside := by
    intro pure
    have atVertex := (mem_orbitFacesAllOnSide_iff R inside exteriorFace).mp pure d
      ((mem_orbitFaceDarts_iff R exteriorFace d).mpr rfl)
    exact u.property (base ▸ atVertex)
  let normalized (f : OrbitFace R) := labels f - labels exteriorFace
  refine ⟨normalized,?_,?_⟩
  · intro f not_pure
    have equal := SourceExteriorFacePropagation.constant rotation sphere.cyclic inside labels
      across outside f exteriorFace not_pure notPure
    simp only [normalized,equal,sub_self]
  · intro e
    have cut : labels (dartOrbitFace R e) ≠ labels (dartOrbitFace R e.symm) ↔
        ((R).edgeOf e).val ∈ p.edges := boundary e
    simpa only [normalized,ne_eq,sub_left_inj] using cut

end
end FourColor.SourceCycleFaceFilling

#check FourColor.SourceCycleFaceFilling.exists_filling
