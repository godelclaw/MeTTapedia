import MettapediaFourColor.NativeFiveSixSimple
import MettapediaFourColor.NativeSmallSeamGeometry

/-!
# The native induction domain has no parallel edges away from the core

A literal off-core digon splits into two triangular caps. The cap away
from the core has only degree-five and degree-six interior vertices, so
its seam has degree sum at least seven. The other cap has interior minimum
degree three, so its seam costs at least six. The two original seam stars
supply at most twelve incidences in total.
-/
namespace FourColor.NativeOffCoreParallelExclusion

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness EulerianSphere
open NativeParallelCutSides NativeParallelCapGeometry NativeParallelCapTriangles
open ReferenceRotationRealization

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (geometry : Geometry R)

section Cut
variable (a b : R.D) (source : R.vertOf a = R.vertOf b)
  (target : R.vertOf (R.alpha a) = R.vertOf (R.alpha b))
  (different : R.edgeOf a ≠ R.edgeOf b) (side : OrbitFace R → Prop)
  (separates : NativeFaceSideRotation.Cut R side (cut R a b))

include geometry source target different separates in
private theorem minimum_sum (minimum : ∀ v, 3 ≤ degree R v) :
    6 ≤ (triangles R side (R.vertOf a)).card +
      (triangles R side (R.vertOf (R.alpha a))).card := by
  obtain ⟨F⟩ := NativeParallelCapGeometry.form R a b source target geometry side separates different
  let : Finite F.Dart := F.finite
  let : Fintype F.Dart := Fintype.ofFinite _
  let : DecidableEq F.Dart := F.decEq
  obtain ⟨point,_⟩ := F.onto ((raw R a b side separates).vertOf (outer R a b side separates))
  let S := NativeTriangularRealization.rotation F.toForm point
  let L := labels R a b geometry side separates F
  let c := core R a b geometry side separates F
  let h := tip R a b geometry side separates F
  have bound := NativeSmallSeamGeometry.degree_sum S
    (NativeTriangularRealization.geometry F.toForm point)
    (NativeParallelCapFrame.seam_edge R a b source target geometry side separates F point) (by
      intro v offC offH
      have off : L v ∉ boundary R a := by
        simp only [boundary,Finset.mem_insert,Finset.mem_singleton,not_or]
        refine ⟨fun same => offC (labels_injective R a b geometry side separates F
          (same.trans (label_core R a b geometry side separates F).symm)),
          fun same => offH (labels_injective R a b geometry side separates F
            (same.trans (label_tip R a b geometry side separates F).symm))⟩
      rw [NativeParallelCapFrame.unchanged R a b source target geometry side separates
        different F point v off]
      exact minimum _)
  change 6 ≤ degree S c + degree S h at bound
  rw [degree_count R a b geometry side separates different F point c,
    degree_count R a b geometry side separates different F point h,label_core,label_tip] at bound
  exact bound

include geometry source target different separates in
private theorem exclude (root : R.D) (off : R.vertOf root ∉ boundary R a)
    (outside : ¬ side (dartOrbitFace R root)) (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ R.vertOf root → degree R v ≤ 6)
    (remote : ∀ v, v ≠ R.vertOf root →
      ¬ (rotationPrimalGraph R).Adj (R.vertOf root) v → 5 ≤ degree R v) : False := by
  let B := boundary R a
  let atEnd := endpoints R a b source target
  have noLeft : R.vertOf root ∉ NativeFaceShores.left R B side :=
    (NativeFaceShores.left_iff R geometry B (cut R a b) side atEnd separates root off).not.mpr
      outside
  have inRight : R.vertOf root ∈ NativeFaceShores.right R B side :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨root,rfl,outside⟩⟩
  have profile (v : V) (here : v ∈ NativeFaceShores.left R B side) (interior : v ∉ B) :
      degree R v = 5 ∨ degree R v = 6 := by
    have away : v ≠ R.vertOf root := fun eq => noLeft (eq ▸ here)
    have notRight : v ∉ NativeFaceShores.right R B side := by
      intro mem
      apply interior
      rw [← NativeFaceShores.intersection R geometry B (cut R a b) side atEnd separates]
      exact Finset.mem_inter.mpr ⟨here,mem⟩
    have far := NativeFaceShores.no_cross R geometry B (cut R a b) side atEnd separates
      here notRight inRight noLeft
    have low := remote v away (fun edge => far edge.symm)
    have high := upper v away
    omega
  have left := NativeFiveSixSimple.seam_sum_of_interior R a b source target geometry side
    separates different profile
  have reverse := NativeParallelCapFrame.complement_cut R a b side separates
  have right := minimum_sum R geometry a b source target different (fun f => ¬ side f) reverse
    minimum
  have first := complementary_count R side (R.vertOf a)
  have second := complementary_count R side (R.vertOf (R.alpha a))
  have upperA := upper (R.vertOf a) (fun eq => off (eq ▸ Finset.mem_insert_self _ _))
  have upperB := upper (R.vertOf (R.alpha a)) (fun eq => off (eq ▸
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  omega

end Cut

include geometry in
theorem away (marked : V) (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ marked → degree R v ≤ 6)
    (remote : ∀ v, v ≠ marked → ¬ (rotationPrimalGraph R).Adj marked v → 5 ≤ degree R v) :
    NativeSimpleCore.Away R marked := by
  intro a b offA offB source target
  by_contra unequal
  have different := NativeSmallSeamGeometry.edge_distinct R source unequal
  obtain ⟨side,separates⟩ := NativeParallelFaceCut.exists_cut R geometry a b source target different
  obtain ⟨root,label⟩ := EulerianSphere.vertex_surjective R geometry marked
  have off : R.vertOf root ∉ boundary R a := by
    simp only [boundary,Finset.mem_insert,Finset.mem_singleton,label,not_or]
    exact ⟨offA.symm,offB.symm⟩
  by_cases here : side (dartOrbitFace R root)
  · have reverse := NativeParallelCapFrame.complement_cut R a b side separates
    exact exclude R geometry a b source target different (fun f => ¬ side f) reverse root off
      (fun absent => absent here) minimum (label.symm ▸ upper) (label.symm ▸ remote)
  · exact exclude R geometry a b source target different side separates root off here minimum
      (label.symm ▸ upper) (label.symm ▸ remote)

end
end FourColor.NativeOffCoreParallelExclusion
