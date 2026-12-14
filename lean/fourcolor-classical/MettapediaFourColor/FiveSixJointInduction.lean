import MettapediaFourColor.NativeEarMidpointContinuation
import MettapediaFourColor.NativeEarSubcubicContinuation
import MettapediaFourColor.NativeEarFanContinuation
import MettapediaFourColor.NativeEarTriangleFront
import MettapediaFourColor.MidpointRecognition
import MettapediaFourColor.FiveSixFifteen

/-!
# One actual dart induction for original sources and their native children

Both strict smaller-map interfaces follow from the same well-founded
induction. The remaining mathematical inputs are the mixed few-ear steps
and the independent small original terminals. These contracts name the
geometric domains left by the checked frontiers.
-/
namespace FourColor.FiveSixJointInduction

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

/-- The remaining native branch may use strict smaller children of either kind. -/
def CloseFewEars : Prop := ∀ {V E : Type} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] (R : RotationSystem.{0, 0, 0} V E) (core : V),
  Geometry R → (∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v) →
  NativeFewEarFrontier.Residual R core →
  (∀ F : NativeEarBatch.Form R (NativeThreeFringeSupply.threes R core),
    ¬ (NativeEarMidpointContinuation.Restored R core F ∨
      NativeEarSubcubicContinuation.Supplied R core F ∨
      NativeEarFanContinuation.Supplied R core F)) →
  (∀ F : NativeEarBatch.Form R (NativeThreeFringeSupply.threes R core),
    TriangleFront.Stalled (rotationPrimalGraph F.map)) →
  NativeTwoSeamContinuation.Smaller R →
  NativeSourceReturnFrontier.SourceSmaller R → (rotationPrimalGraph R).Colorable 4

/-- The small originals require their own colouring argument. -/
def CloseSmallSources : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (rotation : Data G),
  SphericalSixStarSupply.Sphere G rotation → (∀ v, G.degree v = 5 ∨ G.degree v = 6) →
  OriginalMatchedWheelColouring.Residual rotation → FiveSixCoverage.Limits G →
  (∀ marks : V → Prop, ¬ MidpointSubdivision.Pattern rotation marks) →
  TriangleFront.Stalled G → G.Colorable 4

/-- Later reductions can request either strict continuation at the residual source. -/
def ContinueSmallSources : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (rotation : Data G),
  SphericalSixStarSupply.Sphere G rotation → (∀ v, G.degree v = 5 ∨ G.degree v = 6) →
  OriginalMatchedWheelColouring.Residual rotation → FiveSixCoverage.Limits G →
  (∀ marks : V → Prop, ¬ MidpointSubdivision.Pattern rotation marks) →
  TriangleFront.Stalled G →
  NativeTwoSeamContinuation.Smaller rotation.toRotationSystem →
  NativeSourceReturnFrontier.SourceSmaller rotation.toRotationSystem → G.Colorable 4

def NativeAt (n : ℕ) : Prop := ∀ {V E : Type} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] (R : RotationSystem.{0, 0, 0} V E) (core : V),
  Geometry R → (∀ v, 3 ≤ degree R v) → (∀ v, v ≠ core → degree R v ≤ 6) →
  (∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v) →
  (NativeCoreParity.oddOutside R core).card ≤ 12 →
  (∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4) →
  Nat.card R.D = n → (rotationPrimalGraph R).Colorable 4

def SourceAt (n : ℕ) : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (rotation : Data G),
  SphericalSixStarSupply.Sphere G rotation → (∀ v, G.degree v = 5 ∨ G.degree v = 6) →
  Nat.card G.Dart = n → G.Colorable 4

theorem continueJointly (fewEars : CloseFewEars) (smallSources : ContinueSmallSources)
    (n : ℕ) : NativeAt n ∧ SourceAt n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have native {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (R : RotationSystem.{0, 0, 0} V E) (size : Nat.card R.D = n) :
        NativeTwoSeamContinuation.Smaller R := by
      intro _ _ _ _ _ _ S core geom minimum upper remote odd low strict
      exact (ih (Nat.card S.D) (by simpa only [size] using strict)).1
        S core geom minimum upper remote odd low rfl
    have sources {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (R : RotationSystem.{0, 0, 0} V E) (size : Nat.card R.D = n) :
        NativeSourceReturnFrontier.SourceSmaller R := by
      intro _ _ _ G _ rotation sphere degrees strict
      exact (ih (Nat.card G.Dart) (by simpa only [size] using strict)).2
        G rotation sphere (fun v => by
          rcases degrees v with five | six
          · exact Or.inl ((G.degree_instance_independent v _ _).trans five)
          · exact Or.inr ((G.degree_instance_independent v _ _).trans six)) rfl
    constructor
    · intro V E _ _ _ _ R core geom minimum upper remote odd low size
      rcases NativeFewEarFrontier.supplied R core geom minimum upper remote odd low
        (native R size) (sources R size) with solved | terminal
      · exact solved
      · by_cases supplied : ∃ F, NativeEarMidpointContinuation.Restored R core F ∨
            NativeEarSubcubicContinuation.Supplied R core F ∨
            NativeEarFanContinuation.Supplied R core F
        · obtain ⟨F,step⟩ := supplied
          rcases step with read | subcubic | fans
          · exact NativeEarMidpointContinuation.colourable R core F read (sources R size)
          · exact NativeEarSubcubicContinuation.colourable R core F
              (SourceJointEarAbsorption.simple R (NativeThreeFringeSupply.threes R core)
                F terminal.front.simple) subcubic
          · exact NativeEarFanContinuation.colourable R core F fans
        · by_cases fronts : ∀ F : NativeEarBatch.Form R (NativeThreeFringeSupply.threes R core),
              TriangleFront.Stalled (rotationPrimalGraph F.map)
          · exact fewEars R core geom remote terminal (fun F step => supplied ⟨F,step⟩)
              fronts (native R size) (sources R size)
          push Not at fronts
          obtain ⟨F,front⟩ := fronts
          exact NativeEarTriangleFront.colourable R core F
            (SourceJointEarAbsorption.simple R (NativeThreeFringeSupply.threes R core)
              F terminal.front.simple) front
    · intro V _ _ G adjacent rotation sphere degrees size
      have decision : adjacent = (fun _ _ => Classical.propDecidable _) := by
        funext a b
        exact Subsingleton.elim _ _
      subst adjacent
      by_cases base : Fintype.card V ≤ 15
      · exact FiveSixFifteen.colourable rotation sphere degrees base
      rcases OriginalMatchedWheelColouring.supplied rotation sphere degrees
        (native rotation.toRotationSystem size) (sources rotation.toRotationSystem size) with
        solved | terminal
      · exact solved
      · by_cases pattern : ∃ marks : V → Prop, MidpointSubdivision.Pattern rotation marks
        · obtain ⟨marks,chart⟩ := pattern
          exact MidpointSubdivision.colourable_of_smaller rotation chart sphere G
            (by intro _ _ edge; exact Or.inl edge) (sources rotation.toRotationSystem size)
        by_cases front : TriangleFront.Stalled G
        · exact smallSources G rotation sphere degrees terminal
            (FiveSixCoverage.limits rotation sphere degrees terminal (by omega))
            (fun marks chart => pattern ⟨marks,chart⟩) front
            (native rotation.toRotationSystem size) (sources rotation.toRotationSystem size)
        exact TriangleFront.colourable front

theorem jointly (fewEars : CloseFewEars) (smallSources : CloseSmallSources)
    (n : ℕ) : NativeAt n ∧ SourceAt n := by
  apply continueJointly fewEars _ n
  intro V _ _ G _ rotation sphere degrees terminal limits pattern front _ _
  exact smallSources G rotation sphere degrees terminal limits pattern front

theorem colourable (fewEars : CloseFewEars) (smallSources : CloseSmallSources)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6) : G.Colorable 4 :=
  (jointly fewEars smallSources (Nat.card G.Dart)).2 G rotation sphere degrees rfl

end
end FourColor.FiveSixJointInduction
