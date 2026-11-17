import MettapediaFourColor.NativeFourContinuation
import MettapediaFourColor.NativeTwoEarParity

/-!
# Any shared six-valent connector closes a joint ear continuation

The two ears need not be two rotations apart at the core. Their actual
common six-valent neighbour pays the joint parity change and becomes
four-valent. Native cleanup returns an admissible strict smaller map,
with complete reconstruction through both original ears.
-/
namespace FourColor.NativeSharedEarContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (a b : R.D) (geometry : Geometry R)
  (firstThree : degree R (R.vertOf a) = 3)
  (secondThree : degree R (R.vertOf b) = 3)
  (different : R.vertOf a ≠ R.vertOf b)
  (common : R.vertOf (R.alpha b) = R.vertOf (R.alpha a))
  (apart : ¬ (rotationPrimalGraph R).Adj (R.vertOf a) (R.vertOf b))

local notation "S" => NativeThreeStar.reduced R a geometry firstThree
local notation "c" => R.vertOf (R.alpha a)
local notation "T" => NativeTwoEarDeletion.reduced R a b geometry
  firstThree secondThree different common apart
local notation "K" => NativeTwoEarDeletion.core R a b geometry
  firstThree secondThree different common apart

include geometry firstThree secondThree different common apart in
theorem normalized
    (upper : ∀ v, v ≠ c → degree R v ≤ 6)
    (remote : ∀ v, v ≠ c → ¬ (rotationPrimalGraph R).Adj c v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R c).card ≤ 12)
    (x : V) (six : degree R x = 6)
    (firstEdge : (rotationPrimalGraph R).Adj (R.vertOf a) x)
    (secondEdge : (rotationPrimalGraph R).Adj (R.vertOf b) x)
    (coreEdge : (rotationPrimalGraph R).Adj c x) :
    (rotationPrimalGraph R).Colorable 4 ∨ ∃ F : NativeTwoNormalization.Form R, 0 < F.steps := by
  have sphere := NativeTwoEarDeletion.sphere R a b geometry firstThree secondThree
    different common apart
  obtain ⟨higher,lower,_⟩ := NativeTwoEarDeletion.preserves R a b geometry firstThree
    secondThree different common apart upper remote
      (NativeTwelveOddReduction.remote_budget R c odd)
  have budget := (NativeTwoEarDeletion.odd_budget R a b geometry firstThree secondThree
    different common apart x six firstEdge secondEdge coreEdge).trans odd
  obtain ⟨v,edge,four⟩ := NativeTwoEarDeletion.supplied_connector R a b geometry firstThree
    secondThree different common apart x six firstEdge secondEdge coreEdge
  rcases NativeTwoNormalization.normalize (T) (K) sphere higher lower budget
      ⟨v,edge,le_of_eq four⟩ with solved | pending
  · obtain ⟨full,_⟩ := NativeTwoEarDeletion.reconstruct R a b geometry firstThree secondThree
      different common apart solved.some
    exact Or.inl ⟨full⟩
  · obtain ⟨next⟩ := pending
    let d := NativeTwoEarDeletion.secondDart R a b geometry firstThree different common
    let g := NativeThreeStar.sphere_reduced R a geometry firstThree
    let three := NativeTwoEarDeletion.second_degree R a b geometry firstThree secondThree
      different common apart
    let middle := NativeHighCoreContinuation.prepend_three (S) d g three next
    exact Or.inr ⟨NativeHighCoreContinuation.prepend_three R a geometry firstThree middle,
      by simp [NativeHighCoreContinuation.prepend_three]⟩

include geometry firstThree secondThree different common apart in
theorem colourable_of_smaller
    (upper : ∀ v, v ≠ c → degree R v ≤ 6)
    (remote : ∀ v, v ≠ c → ¬ (rotationPrimalGraph R).Adj c v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R c).card ≤ 12)
    (x : V) (six : degree R x = 6)
    (firstEdge : (rotationPrimalGraph R).Adj (R.vertOf a) x)
    (secondEdge : (rotationPrimalGraph R).Adj (R.vertOf b) x)
    (coreEdge : (rotationPrimalGraph R).Adj c x)
    (smaller : NativeTwoSeamContinuation.Smaller R) : (rotationPrimalGraph R).Colorable 4 := by
  rcases normalized R a b geometry firstThree secondThree different common apart
    upper remote odd x six firstEdge secondEdge coreEdge with solved | pending
  · exact solved
  · obtain ⟨next,positive⟩ := pending
    have strict : Nat.card next.map.D < Nat.card R.D := by
      simpa only [Nat.card_eq_fintype_card] using
        NativeTwoNormalization.strict_of_steps R next positive
    have small := smaller next.map next.core next.geometry next.minimum next.upper next.remote
      next.odd next.low strict
    obtain ⟨full,_⟩ := next.reconstruct small.some
    exact ⟨full⟩

omit a b firstThree secondThree different common apart in
include geometry in
theorem supplied (core : V)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
      (rotationPrimalGraph R).Adj v w → degree R w = 6)
    (u v x : V) (firstAway : u ≠ core) (secondAway : v ≠ core)
    (first : degree R u = 3) (second : degree R v = 3) (distinct : u ≠ v)
    (six : degree R x = 6) (firstEdge : (rotationPrimalGraph R).Adj u x)
    (secondEdge : (rotationPrimalGraph R).Adj v x)
    (coreEdge : (rotationPrimalGraph R).Adj core x)
    (smaller : NativeTwoSeamContinuation.Smaller R) : (rotationPrimalGraph R).Colorable 4 := by
  have near (w : V) (away : w ≠ core) (three : degree R w = 3) :
      (rotationPrimalGraph R).Adj w core := by
    by_contra far
    have bound := remote w away (fun edge => far edge.symm)
    omega
  obtain ⟨a,sourceA,targetA⟩ := near u firstAway first
  obtain ⟨b,sourceB,targetB⟩ := near v secondAway second
  have apart : ¬ (rotationPrimalGraph R).Adj u v := by
    intro edge
    have even := isolated u firstAway first v secondAway edge
    omega
  apply colourable_of_smaller R a b geometry (by rw [sourceA]; exact first)
    (by rw [sourceB]; exact second) (by simpa only [sourceA,sourceB] using distinct)
    (targetB.trans targetA.symm) (by simpa only [sourceA,sourceB] using apart)
  · simpa only [targetA] using upper
  · simpa only [targetA] using remote
  · simpa only [targetA] using odd
  · exact six
  · simpa only [sourceA] using firstEdge
  · simpa only [sourceB] using secondEdge
  · simpa only [targetA] using coreEdge
  · exact smaller

end
end FourColor.NativeSharedEarContinuation
