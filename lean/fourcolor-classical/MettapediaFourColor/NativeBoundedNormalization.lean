import MettapediaFourColor.NativeSimpleNormalization

/-!
# Two-star cleanup retains an independently specified odd budget

The marker change at a deleted two-valent core never adds an odd vertex.
The complete normalization therefore keeps the input bound, including
bounds smaller than the twelve-slot continuation frame.
-/
namespace FourColor.NativeBoundedNormalization
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianTwoStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E)

theorem selected (core : V) (geometry : Geometry R)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (budget : ℕ) (ceiling : budget ≤ 12)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ budget)
    (notMinimum : ¬ ∀ v, 3 ≤ degree R v) :
    ∃ d : R.D, ∃ _two : degree R (R.vertOf d) = 2,
      (∀ v, v ≠ R.vertOf (R.alpha d) → degree R v ≤ 6) ∧
      (∀ v, v ≠ R.vertOf (R.alpha d) →
        ¬ (rotationPrimalGraph R).Adj (R.vertOf (R.alpha d)) v → 5 ≤ degree R v) ∧
      (NativeCoreParity.oddOutside R (R.vertOf (R.alpha d))).card ≤ budget := by
  obtain ⟨d, two, marker, higher, lower, _⟩ :=
    NativeSimpleNormalization.selected R core geometry upper remote (odd.trans ceiling) notMinimum
  refine ⟨d, two, higher, lower, ?_⟩
  rcases marker with atHub | atCore
  · have original : (NativeCoreParity.oddOutside R (R.vertOf d)).card ≤ budget := by
      simpa only [atHub] using odd
    exact (NativeTwoCoreRebase.odd_budget R d two).trans original
  · simpa only [atCore] using odd

theorem normalize (core : V) (geometry : Geometry R)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (budget : ℕ) (ceiling : budget ≤ 12)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ budget)
    (low : ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4) :
    (rotationPrimalGraph R).Colorable 4 ∨
      ∃ F : NativeTwoNormalization.Form R,
        (NativeCoreParity.oddOutside F.map F.core).card ≤ budget := by
  generalize size : Fintype.card R.D = n
  induction n using Nat.strong_induction_on generalizing V E with
  | h n ih =>
    by_cases small : Fintype.card V ≤ 4
    · exact Or.inl (SimpleGraph.Colorable.mono small
        (rotationPrimalGraph R).colorable_of_fintype)
    · by_cases minimum : ∀ v, 3 ≤ degree R v
      · exact Or.inr ⟨NativeTwoNormalization.identity R core geometry minimum upper remote
          (odd.trans ceiling) low, odd⟩
      · obtain ⟨d, two, higher, lower, count⟩ :=
          selected R core geometry upper remote budget ceiling odd minimum
        have nonbase : 3 < Fintype.card V := by omega
        let S := EulerianTwoStar.reduced R d geometry two nonbase
        let C := projectVertex R d geometry two nonbase (R.vertOf (R.alpha d))
        have sphere := sphere_reduced R d geometry two nonbase
        have upper' := NativeCoreTwoUpper.upper R d geometry two nonbase higher
        have remote' := NativeCoreTwoStar.remote_minimum R d geometry two nonbase lower
        have odd' := (NativeCoreParity.two_budget R d geometry two nonbase).trans count
        have low' := NativeCoreTwoUpper.supplied_low R d geometry two nonbase higher
        have strict : Fintype.card S.D < n := by
          have balance := dart_count_reduced R d geometry two nonbase
          change Fintype.card S.D + 6 = Fintype.card R.D at balance
          omega
        rcases ih (Fintype.card S.D) strict S C sphere upper' remote' odd' low' rfl with
          solved | normalized
        · obtain ⟨full, _⟩ := NativeCoreTwoStar.reconstruct R d geometry two nonbase solved.some
          exact Or.inl ⟨full⟩
        · obtain ⟨F, bound⟩ := normalized
          exact Or.inr ⟨NativeTwoNormalization.prepend R d geometry two nonbase F, bound⟩

end
end FourColor.NativeBoundedNormalization
