import MettapediaFourColor.NativeEightOddTwoEar

/-!
# Closed native colouring with eight odd vertices outside one core

The one-ear exception is closed by absorbing its odd neighbour at the
four-valent core. The tight two-ear case deletes both ears, folds the
exposed four-centre, and returns to this same geometric induction domain.
All other caps, folds and ear exchanges retain the admitted ceiling.
If no low neighbour is present, Euler forces a two-valent core; rebasing
at one of its neighbours retains the budget and supplies the low fringe.
No source or native colouring induction premise remains in the endpoint.
-/
namespace FourColor.NativeEightOdd
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere
open NativeThreeFringeSupply NativeJointEarSupply

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E)

abbrev Smaller : Prop := NativeSixOdd.Smaller R 8

theorem step (core : V) (geometry : Geometry R) (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 8)
    (low : ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4)
    (smaller : Smaller R) : (rotationPrimalGraph R).Colorable 4 := by
  by_cases seven : (NativeCoreParity.oddOutside R core).card ≤ 7
  · exact NativeSevenOdd.colourable R core geometry upper remote seven
  have full : (NativeCoreParity.oddOutside R core).card = 8 := by omega
  by_cases four : ∃ v, v ≠ core ∧ degree R v = 4
  · obtain ⟨v,away,four⟩ := four
    have near : (rotationPrimalGraph R).Adj core v := by
      by_contra absent
      have higher := remote v away absent
      omega
    obtain ⟨e,source,target⟩ := near
    let d := R.alpha e
    have atCore : EulerianFourStar.neighbour R d 0 = core := by
      change R.vertOf (R.alpha (R.alpha e)) = core
      simpa only [R.alpha_involutive] using source
    apply NativeSixOdd.four_supplied R d geometry (by rw [target]; exact four) minimum
    · simpa only [atCore] using upper
    · simpa only [atCore] using remote
    · simpa only [atCore] using odd
    · exact smaller
    · decide
  have noFour : ∀ v, v ≠ core → degree R v ≠ 4 :=
    fun v away equal => four ⟨v,away,equal⟩
  have degrees := NativeTwelveOddSupply.degrees R core minimum upper noFour
  rcases NativeTwelveOddSupply.paid_or_isolated R core geometry degrees remote with
    paid | isolated
  · exact NativeSixOdd.paid_supplied R core geometry minimum upper remote odd smaller
      (by decide) paid
  by_cases pressure : (NativeCoreParity.oddOutside R core).card < (threes R core).card + 6
  · exact NativeSixOdd.isolated_supplied R core geometry minimum upper remote odd smaller
      (by decide) degrees isolated pressure
  obtain ⟨v,near,bound⟩ := low
  have away : v ≠ core := near.ne.symm
  have three : degree R v = 3 := by
    have lower := minimum v
    have excluded := noFour v away
    omega
  have positive : 1 ≤ (threes R core).card := Finset.card_pos.mpr
    ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,away,three⟩⟩
  by_cases one : (threes R core).card = 1
  · obtain ⟨ear,earset⟩ := Finset.card_eq_one.mp one
    have selected : ear ∈ threes R core := by rw [earset]; simp
    obtain ⟨different,earThree⟩ := (Finset.mem_filter.mp selected).2
    have coreFour : degree R core = 4 := by
      have account := NativeThreeFringeSupply.curvature_balance R core geometry degrees
      omega
    have edge := NativeTightEarPacking.near R core remote ear different earThree
    apply NativeFourCoreEarColouring.supplied R geometry core ear coreFour earThree edge
    · intro w
      by_cases same : w = core
      · rw [same,coreFour]; decide
      · exact upper w same
    · intro w notCore notEar
      rcases degrees w notCore with small | five | six
      · have member : w ∈ threes R core := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,notCore,small⟩
        rw [earset,Finset.mem_singleton] at member
        exact (notEar member).elim
      · omega
      · omega
    · exact odd
  have two : (threes R core).card = 2 := by omega
  by_cases shared : NativeTightEarInterface.Shared R core
  · exact NativeEightOddTwoEar.shared R core geometry upper remote odd isolated smaller shared
  · have tight : (NativeCoreParity.oddOutside R core).card = (threes R core).card + 6 := by omega
    exact NativeEightOddTwoEar.supplied R core geometry minimum degrees remote isolated shared
      tight two smaller

/-- Actual dart descent discharges every smaller-colouring assumption. -/
theorem colourable_of_low (core : V) (geometry : Geometry R)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 8)
    (low : ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4) :
    (rotationPrimalGraph R).Colorable 4 := by
  generalize size : Nat.card R.D = n
  induction n using Nat.strong_induction_on generalizing V E with
  | _ n ih =>
    rcases NativeBoundedNormalization.normalize R core geometry upper remote 8 (by decide) odd low
        with solved | pending
    · exact solved
    · obtain ⟨F,bound⟩ := pending
      have smaller : Smaller F.map := by
        intro W E _ _ _ _ S c sphere _ higher lower count fringe strict
        have below : Nat.card S.D < n := by
          have size : Nat.card F.map.D ≤ Nat.card R.D := by
            simpa only [Nat.card_eq_fintype_card] using NativeTwoNormalization.size_le R F
          omega
        exact ih (Nat.card S.D) below S c sphere higher lower count fringe rfl
      have colour := step F.map F.core F.geometry F.minimum F.upper F.remote bound F.low smaller
      obtain ⟨full,_⟩ := F.reconstruct colour.some
      exact ⟨full⟩

/-- The zero-fringe case has an even two-valent core and rebases without cost. -/
theorem colourable (core : V) (geometry : Geometry R)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 8) :
    (rotationPrimalGraph R).Colorable 4 := by
  by_cases low : ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4
  · exact colourable_of_low R core geometry upper remote odd low
  have high (v : V) (away : v ≠ core) : 5 ≤ degree R v := by
    by_cases near : (rotationPrimalGraph R).Adj core v
    · by_contra small
      exact low ⟨v,near,by omega⟩
    · exact remote v away near
  have degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6 := by
    intro v away
    have lower := high v away
    have higher := upper v away
    omega
  have noEars : (threes R core).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v member
    obtain ⟨away,three⟩ := (Finset.mem_filter.mp member).2
    have lower := high v away
    omega
  have balance := NativeThreeFringeSupply.curvature_balance R core geometry degrees
  have lower := NativeTriangularMinimum.minimum_two R geometry core
  have coreTwo : degree R core = 2 := by omega
  obtain ⟨d,source⟩ := EulerianSphere.vertex_surjective R geometry core
  let next := R.vertOf (R.alpha d)
  have edge : (rotationPrimalGraph R).Adj next core :=
    ⟨R.alpha d,rfl,by simpa only [R.alpha_involutive] using source⟩
  have higher : ∀ v, v ≠ next → degree R v ≤ 6 := by
    intro v _
    by_cases same : v = core
    · rw [same,coreTwo]; decide
    · exact upper v same
  have remote' : ∀ v, v ≠ next → ¬ (rotationPrimalGraph R).Adj next v → 5 ≤ degree R v := by
    intro v _ far
    apply high v
    exact fun same => far (same ▸ edge)
  have even : Even (degree R core) := by rw [coreTwo]; decide
  have budget := (NativeMarkerBudget.even_change R core next even).trans odd
  exact colourable_of_low R next geometry higher remote' budget
    ⟨core,edge,by rw [coreTwo]; decide⟩

end
end FourColor.NativeEightOdd
