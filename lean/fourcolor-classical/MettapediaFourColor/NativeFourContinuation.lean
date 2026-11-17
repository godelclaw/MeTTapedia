import MettapediaFourColor.NativeTriangleContinuation

/-!
# Every noncore four-valent vertex supplies a closed continuation case

Geometry places the marked core at the first neighbour. The opposite
neighbour either repeats it, is joined to it by an actual chord, or gives
a legal fold. The native two-seam split, adaptive triangle split and core
fold cover those three cases without degree-sum or favourable-choice guards.
The strict smaller-map hypothesis remains explicit.
-/
namespace FourColor.NativeFourContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianFourStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4) (minimum : ∀ v, 3 ≤ degree R v)
  (upper : ∀ v, v ≠ neighbour R d 0 → degree R v ≤ 6)
  (remote : ∀ v, v ≠ neighbour R d 0 →
    ¬ (rotationPrimalGraph R).Adj (neighbour R d 0) v → 5 ≤ degree R v)
  (odd : (NativeCoreParity.oddOutside R (neighbour R d 0)).card ≤ 12)
  (smaller : NativeTwoSeamContinuation.Smaller R)

include geometry four minimum upper remote odd smaller in
theorem legal_colourable (legal : LegalPair R d) : (rotationPrimalGraph R).Colorable 4 := by
  let S := reduced R d geometry four minimum legal
  let core := vertexLabel R d legal (neighbour R d 0)
  have sphere := sphere_reduced R d geometry four minimum legal
  have higher := NativeCoreFourUpper.upper R d geometry four minimum legal upper
  have lower := NativeCoreFourFold.remote_minimum R d geometry four minimum legal remote
  have budget := (NativeCoreParity.four_budget R d geometry four minimum legal).trans odd
  have low := NativeCoreFourUpper.supplied_low R d geometry four minimum legal upper
  have colour : (rotationPrimalGraph S).Colorable 4 := by
    rcases NativeTwoNormalization.normalize S core sphere higher lower budget low with
      solved | pending
    · exact solved
    · obtain ⟨next⟩ := pending
      have size : Nat.card next.map.D ≤ Nat.card S.D := by
        simpa only [Nat.card_eq_fintype_card] using NativeTwoNormalization.size_le S next
      have strict : Nat.card S.D < Nat.card R.D := by
        simpa only [Nat.card_eq_fintype_card] using
          reduced_strict_darts R d geometry four minimum legal
      have reduced := smaller next.map next.core next.geometry next.minimum next.upper next.remote
        next.odd next.low (size.trans_lt strict)
      obtain ⟨full,_⟩ := next.reconstruct reduced.some
      exact ⟨full⟩
  obtain ⟨full,_⟩ := FourFoldFourColouring.reconstruct R d geometry four minimum legal colour.some
  exact ⟨full⟩

include geometry four minimum upper remote odd smaller in
theorem colourable_of_smaller : (rotationPrimalGraph R).Colorable 4 := by
  by_cases repeated : neighbour R d 0 = neighbour R d 2
  · exact NativeTwoSeamContinuation.colourable_of_smaller R d geometry four repeated
      upper remote odd smaller
  · by_cases edge : (rotationPrimalGraph R).Adj (neighbour R d 0) (neighbour R d 2)
    · obtain ⟨chord,source,target⟩ := edge
      exact NativeTriangleContinuation.colourable_of_smaller R d geometry four chord source target
        upper remote odd smaller
    · exact legal_colourable R d geometry four minimum upper remote odd smaller ⟨repeated,edge⟩

omit d four upper remote odd in
include geometry minimum smaller in
theorem supplied (core : V)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (hasFour : ∃ v, v ≠ core ∧ degree R v = 4) : (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨v,away,four⟩ := hasFour
  have near : (rotationPrimalGraph R).Adj core v := by
    by_contra far
    have bound := remote v away far
    omega
  obtain ⟨e,source,target⟩ := near
  let d := R.alpha e
  have nativeFour : degree R (R.vertOf d) = 4 := by rw [target]; exact four
  have atCore : neighbour R d 0 = core := by
    change R.vertOf (R.alpha (R.alpha e)) = core
    simpa only [R.alpha_involutive] using source
  apply colourable_of_smaller R d geometry nativeFour minimum
  · simpa only [atCore] using upper
  · simpa only [atCore] using remote
  · simpa only [atCore] using odd
  · exact smaller

end
end FourColor.NativeFourContinuation
