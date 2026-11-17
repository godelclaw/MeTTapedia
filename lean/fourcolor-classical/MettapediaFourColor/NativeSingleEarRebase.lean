import MettapediaFourColor.NativeReserveEarFrontier
import MettapediaFourColor.NativeMarkerBudget

/-!
# A single isolated ear supplies a useful change of the native marker

When the old core has degree four or five, geometry supplies a six-valent
connector adjacent to both the core and the sole ear. Rebasing there retains
remote minimum five and the odd budget. An old degree-four core invokes
native four-continuation; an old degree-five core pays for ear deletion.
Both cases restore one complete source colouring under strict induction.
-/
namespace FourColor.NativeSingleEarRebase

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply
open NativeJointEarSupply

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
    (rotationPrimalGraph R).Adj v w → degree R w = 6)

include geometry degrees remote isolated in
theorem supplied (one : (threes R core).card = 1)
    (coreDegree : degree R core = 4 ∨ degree R core = 5)
    (smaller : NativeTwoSeamContinuation.Smaller R) : (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨u,earset⟩ := Finset.card_eq_one.mp one
  have member : u ∈ threes R core := by rw [earset]; simp
  obtain ⟨away,three⟩ := (Finset.mem_filter.mp member).2
  have unique (v : V) (different : v ≠ core) (three : degree R v = 3) : v = u := by
    have mem : v ∈ threes R core := Finset.mem_filter.mpr ⟨Finset.mem_univ _,different,three⟩
    rwa [earset,Finset.mem_singleton] at mem
  have minimum (v : V) : 3 ≤ degree R v := by
    by_cases same : v = core
    · rw [same]; rcases coreDegree with h | h <;> omega
    · rcases degrees v same with h | h | h <;> omega
  have upper (v : V) : degree R v ≤ 6 := by
    by_cases same : v = core
    · rw [same]; rcases coreDegree with h | h <;> omega
    · rcases degrees v same with h | h | h <;> omega
  have balance := NativeThreeFringeSupply.curvature_balance R core geometry degrees
  have oldBudget : (NativeCoreParity.oddOutside R core).card ≤ 9 := by
    rcases coreDegree with h | h <;> omega
  have firstEdge := NativeTightEarPacking.near R core remote u away three
  obtain ⟨a,source,label⟩ := firstEdge
  have marked : a ∈ marked R core := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,source⟩,by rw [label]; exact three⟩
  let next := target R (R.rho a)
  have six : degree R next = 6 := next_six R core geometry isolated a marked
  have coreEdge : (rotationPrimalGraph R).Adj core next :=
    ⟨R.rho a,(R.vert_rho a).trans source,rfl⟩
  have earEdge : (rotationPrimalGraph R).Adj u next := by
    have edge := EulerianFourStar.consecutive_neighbour_edge R geometry a
    simpa only [next,target,label] using edge
  have lower : ∀ v, v ≠ next → ¬ (rotationPrimalGraph R).Adj next v → 5 ≤ degree R v := by
    intro v _ far
    by_cases same : v = core
    · exact (far (same ▸ coreEdge.symm)).elim
    · rcases degrees v same with h | h | h
      · have equal := unique v same h
        exact (far (equal ▸ earEdge.symm)).elim
      · omega
      · omega
  have budget : (NativeCoreParity.oddOutside R next).card ≤ 12 := by
    have changed := NativeMarkerBudget.change R core next
    omega
  rcases coreDegree with four | five
  · exact NativeFourContinuation.supplied R geometry minimum smaller next
      (fun v _ => upper v) lower budget ⟨core,coreEdge.ne,four⟩
  obtain ⟨d,atEar,atNext⟩ := earEdge
  have nativeThree : degree R (R.vertOf d) = 3 := by rw [atEar]; exact three
  have atMarker : NativeThreeStar.neighbour R d 0 = next := atNext
  have oldCoreEdge : (rotationPrimalGraph R).Adj (R.vertOf d) core := by
    rw [atEar]
    exact ⟨R.alpha a,label,by simpa only [R.alpha_involutive] using source⟩
  obtain ⟨e,src,dst⟩ := oldCoreEdge
  obtain ⟨i,same⟩ := NativeThreeStar.hub_dart R d geometry nativeThree e src
  have value : NativeThreeStar.neighbour R d i = core :=
    (congrArg (fun x => R.vertOf (R.alpha x)) same).trans dst
  have notZero : i ≠ 0 := by
    intro zero
    rw [zero,atMarker] at value
    exact coreEdge.ne value.symm
  have paid := NativeTwelveOddReduction.paid R next geometry minimum
    (fun v _ => upper v) lower budget
      ⟨d,nativeThree,atMarker,i,notZero,by rw [value,five]; decide⟩
  rcases NativeHighCoreContinuation.paid_normalized R next geometry paid with solved | pending
  · exact solved
  obtain ⟨F,positive⟩ := pending
  have strict : Nat.card F.map.D < Nat.card R.D := by
    simpa only [Nat.card_eq_fintype_card] using NativeTwoNormalization.strict_of_steps R F positive
  have colour := smaller F.map F.core F.geometry F.minimum F.upper F.remote F.odd F.low strict
  obtain ⟨full,_⟩ := F.reconstruct colour.some
  exact ⟨full⟩

end
end FourColor.NativeSingleEarRebase
