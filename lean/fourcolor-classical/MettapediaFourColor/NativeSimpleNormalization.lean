import MettapediaFourColor.NativeSimpleMoves
import MettapediaFourColor.NativeTwoNormalization

/-!
# Native cleanup retains the original off-core simplicity invariant

The selected two-star either meets the old core at its first neighbour
or deletes the old marker itself. The latter removes every possible
nonsimple fibre. Terminating cleanup returns an actual existing native
normal form together with its supplied off-core simplicity proof.
-/
namespace FourColor.NativeSimpleNormalization

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianTwoStar NativeSimpleCore

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {V : Type u} {E : Type v}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{u, v, w} V E)

theorem selected (core : V) (geometry : Geometry R)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (notMinimum : ¬ ∀ v, 3 ≤ degree R v) :
    ∃ d : R.D, ∃ _two : degree R (R.vertOf d) = 2,
      (R.vertOf d = core ∨ R.vertOf (R.alpha d) = core) ∧
      (∀ v, v ≠ R.vertOf (R.alpha d) → degree R v ≤ 6) ∧
      (∀ v, v ≠ R.vertOf (R.alpha d) →
        ¬ (rotationPrimalGraph R).Adj (R.vertOf (R.alpha d)) v → 5 ≤ degree R v) ∧
      (NativeCoreParity.oddOutside R (R.vertOf (R.alpha d))).card ≤ 12 := by
  obtain ⟨v,notThree⟩ := not_forall.mp notMinimum
  have minimum := NativeTriangularMinimum.minimum_two R geometry v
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
    exact ⟨d,nativeTwo,Or.inl (source.trans marker),
      NativeTwoCoreRebase.upper R d nativeTwo upper',
      NativeTwoCoreRebase.remote_minimum R d geometry nativeTwo remote',
      (NativeTwoCoreRebase.odd_budget R d nativeTwo).trans odd'⟩
  · have near : (rotationPrimalGraph R).Adj core v := by
      by_contra far
      have bound := remote v marker far
      omega
    obtain ⟨e,source,target⟩ := near
    let d := R.alpha e
    have nativeTwo : degree R (R.vertOf d) = 2 := by rw [target]; exact two
    have atCore : R.vertOf (R.alpha d) = core := by
      simpa only [d,R.alpha_involutive] using source
    exact ⟨d,nativeTwo,Or.inr atCore,by simpa only [atCore] using upper,
      by simpa only [atCore] using remote,by simpa only [atCore] using odd⟩

theorem normalize (core : V) (geometry : Geometry R)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (low : ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4)
    (simple : Away R core) :
    (rotationPrimalGraph R).Colorable 4 ∨
      ∃ F : NativeTwoNormalization.Form R, Away F.map F.core := by
  generalize size : Fintype.card R.D = n
  induction n using Nat.strong_induction_on generalizing V E with
  | h n ih =>
    by_cases small : Fintype.card V ≤ 4
    · exact Or.inl (SimpleGraph.Colorable.mono small
        (rotationPrimalGraph R).colorable_of_fintype)
    · by_cases minimum : ∀ v, 3 ≤ degree R v
      · exact Or.inr ⟨NativeTwoNormalization.identity R core geometry minimum upper remote odd low,
          simple⟩
      · obtain ⟨d,two,marker,upper',remote',odd'⟩ :=
          selected R core geometry upper remote odd minimum
        have nonbase : 3 < Fintype.card V := by omega
        let S := EulerianTwoStar.reduced R d geometry two nonbase
        let C := projectVertex R d geometry two nonbase (R.vertOf (R.alpha d))
        have sphere := sphere_reduced R d geometry two nonbase
        have higher := NativeCoreTwoUpper.upper R d geometry two nonbase upper'
        have lower := NativeCoreTwoStar.remote_minimum R d geometry two nonbase remote'
        have budget := (NativeCoreParity.two_budget R d geometry two nonbase).trans odd'
        have nextLow := NativeCoreTwoUpper.supplied_low R d geometry two nonbase upper'
        have nextSimple : Away S C := by
          rcases marker with hub | adjacent
          · have original : Away R (R.vertOf d) := by simpa only [hub] using simple
            exact away_of_simple S C (NativeSimpleMoves.two_core R geometry d two nonbase original)
          · have away : core ≠ R.vertOf d := by
              rw [← adjacent]
              exact (R.no_self_loops d).symm
            have kept := NativeSimpleMoves.two R core geometry d two nonbase away simple
            change Away S (projectVertex R d geometry two nonbase (R.vertOf (R.alpha d)))
            rw [adjacent]
            exact kept
        have strict : Fintype.card S.D < n := by
          have count := EulerianTwoStar.dart_count_reduced R d geometry two nonbase
          change Fintype.card S.D + 6 = Fintype.card R.D at count
          omega
        rcases ih (Fintype.card S.D) strict S C sphere higher lower budget nextLow nextSimple rfl
          with solved | normalized
        · obtain ⟨full,_⟩ := NativeCoreTwoStar.reconstruct R d geometry two nonbase solved.some
          exact Or.inl ⟨full⟩
        · obtain ⟨F,faithful⟩ := normalized
          exact Or.inr ⟨NativeTwoNormalization.prepend R d geometry two nonbase F,faithful⟩

end
end FourColor.NativeSimpleNormalization
