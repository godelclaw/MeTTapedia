import MettapediaFourColor.CoreTriangleContinuation
import MettapediaFourColor.SourceJointEarAbsorption
import MettapediaFourColor.NativeTightEarBatch

/-!
# Joint ear deletion followed by an actual triangle split

Deleting all isolated ears of a saturated simple map supplies a simple
spherical map with only five/six degrees away from the retained core.
At most five ears give an odd budget of at most seventeen. If that actual
map has a proper triangle split through two five-valent core neighbours,
both induced children are strictly smaller admitted native maps. Their
compatible complete colourings reconstruct the post-ear map and then the
whole original native map. Existence of such a split is not assumed
universally, and the strict native induction input remains explicit.
-/
namespace FourColor.NativeEarTriangleContinuation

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

include remote in
theorem core_degree (old : degree R core = 2 * (threes R core).card + 6) :
    degree F.map (NativeTightEarBatch.marker R core F) = (threes R core).card + 6 := by
  have near : ∀ v ∈ threes R core, (rotationPrimalGraph R).Adj core v := by
    intro v member
    obtain ⟨away,three⟩ := (Finset.mem_filter.mp member).2
    obtain ⟨d,source,target⟩ := NativeTightEarPacking.near R core remote v away three
    exact ⟨d,source,target⟩
  exact SourceJointEarAbsorption.core_degree R (threes R core) F core
    (by simp [threes]) near old

include geometry degrees remote isolated noShared in
theorem odd_budget (old : degree R core = 2 * (threes R core).card + 6)
    (few : (threes R core).card ≤ 5) :
    (NativeCoreParity.oddOutside F.map (NativeTightEarBatch.marker R core F)).card ≤ 17 := by
  have profile : ∀ v, v ≠ c → degree F.map v = 3 ∨ degree F.map v = 5 ∨ degree F.map v = 6 := by
    intro v away
    exact Or.inr (NativeTightEarBatch.outside_degrees R core geometry degrees remote isolated
      noShared F v away)
  have empty : threes F.map c = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v member
    obtain ⟨away,three⟩ := (Finset.mem_filter.mp member).2
    rcases NativeTightEarBatch.outside_degrees R core geometry degrees remote isolated
        noShared F v away with five | six <;> omega
  have balance := curvature_balance F.map c F.geometry profile
  rw [empty,Finset.card_empty,core_degree R core remote F old] at balance
  omega

include geometry degrees remote isolated noShared in
theorem colourable (simple : NativeSimpleCore.Simple R)
    (old : degree R core = 2 * (threes R core).card + 6)
    (few : (threes R core).card ≤ 5)
    {left right : Finset F.Vertex}
    (split : Split (rotationPrimalGraph F.map) Finset.univ left right)
    (a b : F.Vertex) (shared : left ∩ right = {NativeTightEarBatch.marker R core F,a,b})
    (notA : NativeTightEarBatch.marker R core F ≠ a)
    (notB : NativeTightEarBatch.marker R core F ≠ b) (different : a ≠ b)
    (aFive : degree F.map a = 5) (bFive : degree F.map b = 5)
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
  have count : NativeCoreParity.oddOutside source.toRotationSystem c =
      NativeCoreParity.oddOutside F.map c := by
    ext v
    simp only [NativeCoreParity.oddOutside,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [EulerianSimpleColouring.degree,compare]
  have budget : (NativeCoreParity.oddOutside source.toRotationSystem c).card ≤ 17 := by
    rw [count]
    exact odd_budget R core geometry degrees remote isolated noShared F old few
  have darts : Nat.card (rotationPrimalGraph F.map).Dart = Nat.card F.map.D :=
    Nat.card_congr (NativeSimpleRealization.dartEquiv F.map faithful).symm
  have size : Nat.card (rotationPrimalGraph F.map).Dart ≤ Nat.card R.D := by
    have drop := F.dart_count
    simp only [← Nat.card_eq_fintype_card] at drop
    omega
  have coloured := CoreTriangleContinuation.colourable (rotationPrimalGraph F.map) source spherical
    split c a b shared notA notB different sourceProfile (by rwa [compare]) (by rwa [compare])
    budget R size smaller
  obtain ⟨full,_⟩ := F.reconstruct coloured.some
  exact ⟨full⟩

end
end FourColor.NativeEarTriangleContinuation
