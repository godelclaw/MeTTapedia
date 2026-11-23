import MettapediaFourColor.NativeFiveSixSeamSupply
import MettapediaFourColor.NativeParallelCapFrame
import MettapediaFourColor.NativeSimpleCore

/-!
# Five/six native triangular spheres have no parallel edges

Cut a hypothetical parallel pair and normalize both literal caps. Away
from their two adjacent seam vertices every degree stays five or six.
Each seam therefore has degree sum at least seven. Complementary source
incidences make their combined sum at most twelve, a contradiction.
-/
namespace FourColor.NativeFiveSixSimple

open SimpleGraph Equiv Equiv.Perm Hypermap Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere NativeParallelCutSides NativeParallelCapGeometry
open NativeParallelCapTriangles ReferenceRotationRealization

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (a b : R.D)
  (source : R.vertOf a = R.vertOf b)
  (target : R.vertOf (R.alpha a) = R.vertOf (R.alpha b))
  (geometry : Geometry R) (side : OrbitFace R → Prop)
  (separates : NativeFaceSideRotation.Cut R side (cut R a b))
  (different : R.edgeOf a ≠ R.edgeOf b)

include source target geometry separates different in
theorem seam_sum_of_interior (degrees : ∀ v ∈ NativeFaceShores.left R (boundary R a) side,
    v ∉ boundary R a → degree R v = 5 ∨ degree R v = 6) :
    7 ≤ (triangles R side (R.vertOf a)).card +
      (triangles R side (R.vertOf (R.alpha a))).card := by
  obtain ⟨F⟩ := NativeParallelCapGeometry.form R a b source target geometry side separates different
  let : Finite F.Dart := F.finite
  let : Fintype F.Dart := Fintype.ofFinite _
  let : DecidableEq F.Dart := F.decEq
  let raw := NativeParallelCapGeometry.raw R a b side separates
  obtain ⟨point,_⟩ := F.onto (raw.vertOf (NativeParallelCapGeometry.outer R a b side separates))
  let S := NativeTriangularRealization.rotation F.toForm point
  let c := core R a b geometry side separates F
  let h := tip R a b geometry side separates F
  let L := labels R a b geometry side separates F
  have profile : NativeFiveSixSeamReduction.Profile S c h := by
    intro v notC notH
    have away : L v ∉ boundary R a := by
      simp only [boundary,Finset.mem_insert,Finset.mem_singleton,not_or]
      constructor
      · intro same
        exact notC (labels_injective R a b geometry side separates F
          (same.trans (label_core R a b geometry side separates F).symm))
      · intro same
        exact notH (labels_injective R a b geometry side separates F
          (same.trans (label_tip R a b geometry side separates F).symm))
    rw [NativeParallelCapFrame.unchanged R a b source target geometry side separates
      different F point v away]
    exact degrees (L v) (NativeFaceSideShore.member R (boundary R a) side
      (rawLabels R a b geometry side separates F v)) away
  have bound := NativeFiveSixSeamSupply.degree_sum S
    (NativeTriangularRealization.geometry F.toForm point) c h profile
    (NativeParallelCapFrame.seam_edge R a b source target geometry side separates F point)
  rw [degree_count R a b geometry side separates different F point c,
    degree_count R a b geometry side separates different F point h,
    label_core,label_tip] at bound
  exact bound

include source target geometry separates different in
theorem seam_sum (degrees : ∀ v, degree R v = 5 ∨ degree R v = 6) :
    7 ≤ (triangles R side (R.vertOf a)).card +
      (triangles R side (R.vertOf (R.alpha a))).card :=
  seam_sum_of_interior R a b source target geometry side separates different
    (fun v _ _ => degrees v)

omit a b source target side separates different in
include geometry in
theorem simple (degrees : ∀ v, degree R v = 5 ∨ degree R v = 6) :
    NativeSimpleCore.Simple R := by
  intro a b source target
  by_contra different
  have edges : R.edgeOf a ≠ R.edgeOf b := by
    intro same
    rcases R.edge_fiber_two_cases rfl same with equal | reverse
    · exact different equal
    · rw [reverse] at source
      exact R.no_self_loops b source.symm
  obtain ⟨side,separates⟩ := NativeParallelFaceCut.exists_cut R geometry a b source target edges
  have reverse := NativeParallelCapFrame.complement_cut R a b side separates
  have first := seam_sum R a b source target geometry side separates edges degrees
  have second := seam_sum R a b source target geometry (fun f => ¬ side f) reverse edges degrees
  have atA := complementary_count R side (R.vertOf a)
  have atB := complementary_count R side (R.vertOf (R.alpha a))
  have aDegree := degrees (R.vertOf a)
  have bDegree := degrees (R.vertOf (R.alpha a))
  omega

end
end FourColor.NativeFiveSixSimple
