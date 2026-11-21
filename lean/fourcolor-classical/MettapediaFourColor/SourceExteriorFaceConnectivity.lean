import MettapediaFourColor.SourceExteriorFacePropagation
import MettapediaFourColor.SourceFaceStarConnectivity

/-!
# A connected original exterior connects all nonpure source faces

The existing exterior-observation propagation law is applied to the
predicate of reachability in the actual nonpure-face graph. Every edge
incident to an exterior vertex has both facial sides in this graph.
This supplies the complementary connected shore without a contour input.
-/
namespace FourColor.SourceExteriorFaceConnectivity

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24PlanarBondBoundaryOrder

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (side : V → Prop)

local notation "R" => rotation.toRotationSystem
local notation "H" => NativeTriangularDual.graph rotation sphere
local notation "faces" => SourceRegionEuler.faces rotation side
abbrev graph := (H).induce {f | f ∉ faces}

theorem not_pure (d : G.Dart) (away : ¬ side d.fst) : dartOrbitFace R d ∉ faces := by
  intro selected
  exact away ((mem_orbitFacesAllOnSide_iff R side _).mp selected d
    ((mem_orbitFaceDarts_iff R _ _).mpr rfl))

include sphere in
theorem preconnected (outside : (G.induce {v | ¬ side v}).Connected) :
    (graph rotation sphere side).Preconnected := by
  intro f g
  let observe (a : OrbitFace R) : Prop :=
    ∃ member : a ∉ faces, (graph rotation sphere side).Reachable f ⟨a,member⟩
  have across (d : G.Dart) (away : ¬ side d.fst) :
      observe (dartOrbitFace R d) = observe (dartOrbitFace R d.symm) := by
    have left := not_pure rotation side d away
    have right : dartOrbitFace R d.symm ∉ faces := by
      have source : ((R).phi d.symm).fst = d.fst := (R).vert_rho _
      have absent := not_pure rotation side ((R).phi d.symm) (source ▸ away)
      simpa only [dartOrbitFace_phi_eq] using absent
    have adjacent : (graph rotation sphere side).Adj
        ⟨dartOrbitFace R d,left⟩ ⟨dartOrbitFace R d.symm,right⟩ :=
      SourceFaceStarConnectivity.reverse_adjacent rotation sphere d
    apply propext
    constructor
    · rintro ⟨_,reachable⟩
      exact ⟨right,reachable.trans adjacent.reachable⟩
    · rintro ⟨_,reachable⟩
      exact ⟨left,reachable.trans adjacent.symm.reachable⟩
  have equal := SourceExteriorFacePropagation.constant rotation sphere.cyclic side observe
    across outside f.val g.val f.property g.property
  have initial : observe f.val := ⟨f.property,.rfl⟩
  rw [equal] at initial
  obtain ⟨_,reachable⟩ := initial
  exact reachable

include sphere in
theorem connected (outside : (G.induce {v | ¬ side v}).Connected) :
    (graph rotation sphere side).Connected := by
  obtain ⟨v⟩ := outside.nonempty
  obtain ⟨d,source⟩ := EulerianSphere.vertex_surjective R (EulerianSphere.ofSimple rotation sphere)
    v.val
  have outsideD : ¬ side d.fst := by
    change d.fst = v.val at source
    rw [source]
    exact v.property
  have absent := not_pure rotation side d outsideD
  let : Nonempty ↑({f : OrbitFace R | f ∉ faces}) := ⟨⟨dartOrbitFace R d,absent⟩⟩
  exact ⟨preconnected rotation sphere side outside⟩

end
end FourColor.SourceExteriorFaceConnectivity
