import MettapediaFourColor.CoreTriangleCapAdmission
import MettapediaFourColor.NativeTwoSeamContinuation

/-!
# A two-pentagon triangle split is a closed strict continuation branch

Both literal induced spherical caps satisfy the native induction domain.
Complete child colourings are aligned by one permutation on their common
triangle and reconstruct the source. The strict induction hypothesis is
explicit; universal split supply and the final induction remain separate.
-/
namespace FourColor.CoreTriangleContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere CliqueSeparatorColouring
open CoreTriangleCapGeometry

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  (rotation : SimpleGraphDartRotation.Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  {left right : Finset V} (split : Split G Finset.univ left right)
  (core a b : V) (shared : left ∩ right = {core,a,b})
  (notA : core ≠ a) (notB : core ≠ b) (different : a ≠ b)
  (degrees : ∀ v, v ≠ core → G.degree v = 5 ∨ G.degree v = 6)
  (aFive : G.degree a = 5) (bFive : G.degree b = 5)
  (budget : (NativeCoreParity.oddOutside rotation.toRotationSystem core).card ≤ 17)
  {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
  (parent : RotationSystem.{0, 0, 0} W F)
  (size : Nat.card G.Dart ≤ Nat.card parent.D)
  (smaller : NativeTwoSeamContinuation.Smaller parent)

include sphere split shared notA notB different degrees aFive bFive budget size smaller in
theorem cap_colour (outer : (G.induce (left : Set V)).Dart) :
    (rotationPrimalGraph (cap G rotation left outer)).Colorable 4 := by
  obtain ⟨geometry,minimum,upper,remote,odd,low,strict⟩ :=
    CoreTriangleCapAdmission.supplied G rotation sphere split core a b shared outer
      notA notB different degrees aFive bFive budget
  exact smaller (cap G rotation left outer) (seamVertex core a b shared core (by simp))
    geometry minimum upper remote odd low (strict.trans_le size)

include sphere split shared notA notB different degrees aFive bFive budget size smaller in
theorem colourable : G.Colorable 4 := by
  let cut := IntrinsicSphericalAssembly.cut_of_split G rotation sphere split
  have lc : (G.induce (left : Set V)).Colorable 4 := by
    have colour := cap_colour G rotation sphere split core a b shared notA notB different
      degrees aFive bFive budget parent size smaller cut.outerLeft
    simpa only [EulerianSimpleColouring.primal] using colour
  let reversed := CliqueShoreGeometry.reverse_split G split
  have reverseShared : right ∩ left = {core,a,b} := (Finset.inter_comm right left).trans shared
  have rc : (G.induce (right : Set V)).Colorable 4 := by
    have colour := cap_colour G rotation sphere reversed core a b reverseShared notA notB different
      degrees aFive bFive budget parent size smaller cut.outerRight
    simpa only [EulerianSimpleColouring.primal] using colour
  obtain ⟨_,whole,_,_⟩ := IntrinsicSphericalAssembly.reconstruct G rotation cut lc.some rc.some
  exact ⟨whole⟩

end
end FourColor.CoreTriangleContinuation
