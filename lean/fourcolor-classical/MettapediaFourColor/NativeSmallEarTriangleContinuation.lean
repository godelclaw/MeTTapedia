import MettapediaFourColor.NativeEarTriangleContinuation
import MettapediaFourColor.CoreTenTriangleContinuation

/-!
# At most four saturated ears admit every proper core triangle split

The actual joint ear child has core degree at most ten and all other
degrees five or six. Every proper triangle through that core, including
one or two six-valent seam vertices, supplies admitted strict caps.
Their compatible colourings reconstruct the joint ear child and then
the complete parent. Universal triangle occurrence is not assumed.
-/
namespace FourColor.NativeSmallEarTriangleContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere CliqueSeparatorColouring
open NativeThreeFringeSupply NativeJointEarSupply NativeTightEarInterface

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
    (rotationPrimalGraph R).Adj v w → degree R w = 6)
  (noShared : ¬ Shared R core) (F : NativeEarBatch.Form R (threes R core))

local notation "c" => NativeTightEarBatch.marker R core F

include geometry degrees remote isolated noShared in
theorem colourable (simple : NativeSimpleCore.Simple R)
    (old : degree R core = 2 * (threes R core).card + 6)
    (few : (threes R core).card ≤ 4)
    {left right : Finset F.Vertex}
    (split : Split (rotationPrimalGraph F.map) Finset.univ left right)
    (a b : F.Vertex) (shared : left ∩ right = {NativeTightEarBatch.marker R core F,a,b})
    (notA : NativeTightEarBatch.marker R core F ≠ a)
    (notB : NativeTightEarBatch.marker R core F ≠ b) (different : a ≠ b)
    (smaller : NativeTwoSeamContinuation.Smaller R) :
    (rotationPrimalGraph R).Colorable 4 := by
  let faithful := SourceJointEarAbsorption.simple R (threes R core) F simple
  let source := NativeSimpleRealization.data F.map faithful
  have spherical := NativeSimpleRealization.sphere F.map faithful F.geometry
  have compare (v : F.Vertex) : (rotationPrimalGraph F.map).degree v = degree F.map v :=
    ((rotationPrimalGraph F.map).degree_instance_independent v _ _).trans
      (NativeSimpleRealization.degree F.map faithful v)
  have sourceProfile (v : F.Vertex) (away : v ≠ c) :
      (rotationPrimalGraph F.map).degree v = 5 ∨ (rotationPrimalGraph F.map).degree v = 6 := by
    rw [compare]
    exact NativeTightEarBatch.outside_degrees R core geometry degrees remote isolated
      noShared F v away
  have arity : (rotationPrimalGraph F.map).degree c ≤ 10 := by
    rw [compare,NativeEarTriangleContinuation.core_degree R core remote F old]
    omega
  have darts : Nat.card (rotationPrimalGraph F.map).Dart = Nat.card F.map.D :=
    Nat.card_congr (NativeSimpleRealization.dartEquiv F.map faithful).symm
  have size : Nat.card (rotationPrimalGraph F.map).Dart ≤ Nat.card R.D := by
    have drop := F.dart_count
    simp only [← Nat.card_eq_fintype_card] at drop
    omega
  have coloured := CoreTenTriangleContinuation.colourable (rotationPrimalGraph F.map) source
    spherical split c a b shared notA notB different sourceProfile arity R size smaller
  obtain ⟨full,_⟩ := F.reconstruct coloured.some
  exact ⟨full⟩

end
end FourColor.NativeSmallEarTriangleContinuation
