import MettapediaFourColor.OriginalSixStarColouring
import MettapediaFourColor.LocalMatchedWheelContinuation

/-!
# Original entry also consumes disjoint pentagon pairs on a six-valent rim

After excluding a nontrivial induced pentagon cut, the original sphere
supplies every geometric guard of the local matched-wheel law. Adjacent
pentagon pairs pay for the actual overlap cost. The rule consumes only
the strict native induction hypothesis, irrespective of the source size.
-/
namespace FourColor.OriginalMatchedWheelColouring

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)

def HasMatchedSix : Prop := ∃ d : G.Dart, G.degree d.fst = 6 ∧
  ∃ pairs : Finset (EvenWheelBoundaryReading.Index 1), (∀ i ∈ pairs, i + 1 ∉ pairs) ∧
    ∀ i, G.degree (EvenWheelAttachmentReading.petal rotation d i) =
      if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6

theorem colourable (sphere : SphericalSixStarSupply.Sphere G rotation)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6) (matched : HasMatchedSix rotation)
    (smaller : NativeTwoSeamContinuation.Smaller rotation.toRotationSystem) : G.Colorable 4 := by
  rcases NativeFiveSixColouringAlternative.colourable_or_filled rotation sphere degrees
      with solved | filled
  · exact solved
  obtain ⟨d,arity,pairs,disjoint,profile⟩ := matched
  have odd : MatchedWheelOddBudget.originalOdd (G := G) = SixStarCounting.defects G := by
    ext v
    simp only [MatchedWheelOddBudget.originalOdd,SixStarCounting.defects,Finset.mem_filter,
      Finset.mem_univ,true_and]
    rcases degrees v with five | six
    · rw [five]
      decide
    · rw [six]
      decide
  have budget := SphericalSixStarSupply.defects_twelve G rotation sphere degrees
  have domain := LocalWheelDomain.ofGlobal rotation
    (OriginalWheelSupply.geometry rotation sphere degrees filled) d.fst
  exact LocalMatchedWheelContinuation.supplied rotation d domain arity pairs profile
    (by decide) disjoint sphere (fun v _ => degrees v) (by rw [odd,budget]; omega) smaller

def Residual : Prop := Fintype.card V ≤ 72 ∧
  ¬ SixStarCounting.AllSixStar G ∧ ¬ HasMatchedSix rotation ∧
  ∀ C : cycleGraph 5 ↪g G, ∃ v, G.degree v = 5 ∧ ∀ i, G.Adj v (C i)

theorem supplied (sphere : SphericalSixStarSupply.Sphere G rotation)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (smaller : NativeTwoSeamContinuation.Smaller rotation.toRotationSystem)
    (sources : NativeSourceReturnFrontier.SourceSmaller rotation.toRotationSystem) :
    G.Colorable 4 ∨ Residual rotation := by
  by_cases matched : HasMatchedSix rotation
  · exact Or.inl (colourable rotation sphere degrees matched smaller)
  rcases OriginalSixStarColouring.colourable_or_terminal rotation sphere degrees smaller sources
    with solved | ⟨small,noSix,filled⟩
  · exact Or.inl solved
  · exact Or.inr ⟨small,noSix,matched,filled⟩

end
end FourColor.OriginalMatchedWheelColouring
