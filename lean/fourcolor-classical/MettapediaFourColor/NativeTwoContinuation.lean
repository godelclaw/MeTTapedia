import MettapediaFourColor.NativeTwoCoreRebase

/-!
# Geometry selects a two-star with the correct core marker

A low noncore vertex is adjacent to the marked core. If the degree-two
vertex is the marker itself, the two-star rebase supplies a new marker.
Thus normalization need not assume that the original marker survives.
-/
namespace FourColor.NativeTwoContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (core : V) (geometry : Geometry R)

include geometry

theorem selected
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (notMinimum : ¬ ∀ v, 3 ≤ degree R v) :
    ∃ d : R.D, degree R (R.vertOf d) = 2 ∧
      (∀ v, v ≠ R.vertOf (R.alpha d) → degree R v ≤ 6) ∧
      (∀ v, v ≠ R.vertOf (R.alpha d) →
        ¬ (rotationPrimalGraph R).Adj (R.vertOf (R.alpha d)) v → 5 ≤ degree R v) ∧
      (NativeCoreParity.oddOutside R (R.vertOf (R.alpha d))).card ≤ 12 := by
  obtain ⟨v,notThree⟩ := not_forall.mp notMinimum
  have low := NativeTriangularMinimum.minimum_two R geometry v
  have two : degree R v = 2 := by omega
  by_cases marker : v = core
  · obtain ⟨d,source⟩ := EulerianSphere.vertex_surjective R geometry v
    have nativeTwo : degree R (R.vertOf d) = 2 := by rwa [source]
    have upper' : ∀ v, v ≠ R.vertOf d → degree R v ≤ 6 := by
      simpa only [source,marker] using upper
    have remote' : ∀ v, v ≠ R.vertOf d →
        ¬ (rotationPrimalGraph R).Adj (R.vertOf d) v → 5 ≤ degree R v := by
      simpa only [source,marker] using remote
    have odd' : (NativeCoreParity.oddOutside R (R.vertOf d)).card ≤ 12 := by
      simpa only [source,marker] using odd
    exact ⟨d,nativeTwo,NativeTwoCoreRebase.upper R d nativeTwo upper',
      NativeTwoCoreRebase.remote_minimum R d geometry nativeTwo remote',
      (NativeTwoCoreRebase.odd_budget R d nativeTwo).trans odd'⟩
  · have near : (rotationPrimalGraph R).Adj core v := by
      by_contra absent
      have bound := remote v marker absent
      omega
    obtain ⟨e,source,target⟩ := near
    let d := R.alpha e
    have nativeTwo : degree R (R.vertOf d) = 2 := by rw [target]; exact two
    have atCore : R.vertOf (R.alpha d) = core := by
      simpa only [d,R.alpha_involutive] using source
    refine ⟨d,nativeTwo,?_,?_,?_⟩
    · simpa only [atCore] using upper
    · simpa only [atCore] using remote
    · simpa only [atCore] using odd

end
end FourColor.NativeTwoContinuation
