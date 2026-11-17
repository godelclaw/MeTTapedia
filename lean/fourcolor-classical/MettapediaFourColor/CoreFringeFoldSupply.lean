import MettapediaFourColor.CoreFringeCurvature
import MettapediaFourColor.FourFoldFourColouring
import MettapediaFourColor.EulerianFourStarSupply
import MettapediaFourColor.EulerianSimpleColouring

/-!
# A curvature-localized core supplies an actual strict four-valent fold

At most five remote degree-five vertices force a low-degree neighbour.
Under minimum degree four, it is four-valent. Original sphere geometry
supplies a legal opposite pair; its actual smaller spherical map has twelve
fewer darts and reconstructs every complete four-colouring. Preservation
of the remote-curvature condition by a whole reduction programme is separate.
-/
namespace FourColor.CoreFringeFoldSupply

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open EulerianSphere EulerianDartGeometry EulerianFourStar
open GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (minimum : ∀ v, 4 ≤ G.degree v)

local notation "R" => rotation.toRotationSystem
local notation "geometry" => EulerianSphere.ofSimple rotation sphere

include minimum in
theorem nativeMinimum : ∀ v, 4 ≤ EulerianSphere.degree R v := by
  intro v
  rw [EulerianSimpleColouring.degree]
  exact minimum v

include minimum in
theorem nativeMinimumThree : ∀ v, 3 ≤ EulerianSphere.degree R v :=
  fun v => le_trans (by decide) (nativeMinimum rotation minimum v)

include sphere minimum in
theorem supplied (core : V)
    (remote : ∀ v, v ≠ core → ¬ G.Adj core v → 5 ≤ G.degree v)
    (few : (CoreFringeCurvature.remoteFive G core).card ≤ 5) :
    ∃ d : G.Dart, G.Adj core d.fst ∧ ∃ four : EulerianSphere.degree R d.fst = 4,
      ∃ legal : LegalPair R d,
        Geometry (reduced R d geometry four (nativeMinimumThree rotation minimum) legal) ∧
        Fintype.card (reduced R d geometry four (nativeMinimumThree rotation minimum) legal).D + 12 =
          Fintype.card G.Dart ∧
        ∀ C : (rotationPrimalGraph
            (reduced R d geometry four (nativeMinimumThree rotation minimum) legal)).Coloring (Fin 4),
          ∃ full : G.Coloring (Fin 4), ∀ v, v ≠ d.fst →
            full v = C (vertexLabel R d legal v) := by
  obtain ⟨v,near,low⟩ :=
    CoreFringeCurvature.spherical_supplier G core rotation sphere remote few
  have four : G.degree v = 4 := by have lower := minimum v; omega
  obtain ⟨w,adjacent⟩ := (G.degree_pos_iff_exists_adj v).mp (by omega)
  let d : G.Dart := ⟨(v,w),adjacent⟩
  have nativeFour : EulerianSphere.degree R ((R).vertOf d) = 4 :=
    (EulerianSimpleColouring.degree G rotation v).trans four
  obtain ⟨x,same,xFour,legal⟩ := EulerianFourStarSupply.supplied_fold R d
    geometry nativeFour (nativeMinimumThree rotation minimum)
  refine ⟨x,?_,xFour,legal,
    sphere_reduced R x geometry xFour (nativeMinimumThree rotation minimum) legal,
    reduced_dart_count R x geometry xFour (nativeMinimumThree rotation minimum) legal,?_⟩
  · change x.fst = v at same
    rw [same]
    exact near
  · intro C
    obtain ⟨D,agrees⟩ := FourFoldFourColouring.reconstruct R x geometry xFour
      (nativeMinimumThree rotation minimum) legal C
    let full : G.Coloring (Fin 4) := .mk D (by
      intro a b edge
      apply D.valid
      simpa only [EulerianSimpleColouring.primal] using edge)
    exact ⟨full,agrees⟩

end
end FourColor.CoreFringeFoldSupply
