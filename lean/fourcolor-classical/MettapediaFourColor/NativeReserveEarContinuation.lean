import MettapediaFourColor.NativeReserveThreeContinuation
import MettapediaFourColor.NativeTightEarPacking
import MettapediaFourColor.NativeTwoSeamContinuation

/-!
# A spare odd slot and a second actual ear supply strict continuation

The second degree-three vertex remains a low neighbour after deleting the
first. The proved unpaid cost is at most one odd vertex. Thus an original
budget of eleven suffices for actual native cleanup and strict descent.
No tight packing, isolated-neighbour assumption or new wheel is needed.
-/
namespace FourColor.NativeReserveEarContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar NativeThreeFringeSupply

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)

include geometry in
theorem supplied (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (reserve : (NativeCoreParity.oddOutside R core).card ≤ 11)
    (two : 2 ≤ (threes R core).card)
    (smaller : NativeTwoSeamContinuation.Smaller R) : (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨a,ha,b,hb,different⟩ := Finset.one_lt_card.mp (by omega : 1 < (threes R core).card)
  obtain ⟨aAway,aThree⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨bAway,bThree⟩ := (Finset.mem_filter.mp hb).2
  have firstEdge := NativeTightEarPacking.near R core remote a aAway aThree
  have secondEdge := NativeTightEarPacking.near R core remote b bAway bThree
  obtain ⟨e,source,target⟩ := firstEdge
  let d := R.alpha e
  have three : degree R (R.vertOf d) = 3 := by rw [target]; exact aThree
  have atCore : neighbour R d 0 = core := by
    change R.vertOf (R.alpha (R.alpha e)) = core
    simpa only [R.alpha_involutive] using source
  have upper' : ∀ v, v ≠ neighbour R d 0 → degree R v ≤ 6 := by
    simpa only [atCore] using upper
  have remote' : ∀ v, v ≠ neighbour R d 0 →
      ¬ (rotationPrimalGraph R).Adj (neighbour R d 0) v → 5 ≤ degree R v := by
    simpa only [atCore] using remote
  have reserve' : (NativeCoreParity.oddOutside R (neighbour R d 0)).card ≤ 11 := by
    simpa only [atCore] using reserve
  have otherLow : ∃ x, (rotationPrimalGraph R).Adj (neighbour R d 0) x ∧
      x ≠ R.vertOf d ∧ degree R x ≤ 4 := by
    refine ⟨b,?_,?_,by omega⟩
    · simpa only [atCore] using secondEdge
    · rw [target]
      exact different.symm
  rcases NativeReserveThreeContinuation.normalized R d geometry three upper' remote'
      reserve' otherLow with solved | normalized
  · exact solved
  obtain ⟨F,positive⟩ := normalized
  have strict : Nat.card F.map.D < Nat.card R.D := by
    simpa only [Nat.card_eq_fintype_card] using NativeTwoNormalization.strict_of_steps R F positive
  have colour := smaller F.map F.core F.geometry F.minimum F.upper F.remote F.odd F.low strict
  obtain ⟨full,_⟩ := F.reconstruct colour.some
  exact ⟨full⟩

end
end FourColor.NativeReserveEarContinuation
