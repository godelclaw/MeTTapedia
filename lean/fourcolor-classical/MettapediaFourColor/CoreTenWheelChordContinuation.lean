import MettapediaFourColor.WheelChordTriangleSplit
import MettapediaFourColor.CoreTenTriangleContinuation

/-!
# An actual rim chord closes the low-core continuation branch

The spherical source itself supplies the split from the chord and its
two flanks. Both actual caps are admitted, smaller and jointly
reconstructible. No separator occurrence premise or boundary colouring
is assumed; the strict native induction hypothesis remains explicit.
-/
namespace FourColor.CoreTenWheelChordContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness ExceptionalOverlap EvenWheelBoundaryReading

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (d : G.Dart) {n : ℕ} (arity : G.degree d.fst = n + 5)
  (tri : Triangular rotation) (minimum : ∀ v, 3 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)
  (coreBound : G.degree d.fst ≤ 10)
  {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
  (parent : RotationSystem.{0, 0, 0} W F)
  (size : Nat.card G.Dart ≤ Nat.card parent.D)
  (smaller : NativeTwoSeamContinuation.Smaller parent)

include sphere arity tri minimum degrees coreBound size smaller in
theorem colourable (i j : Fin (n + 5))
    (chord : G.Adj (petal rotation d i) (petal rotation d j))
    (previous : j ≠ i - 1) (next : j ≠ i + 1) : G.Colorable 4 := by
  obtain ⟨left,right,split,shared⟩ := WheelChordTriangleSplit.supplied rotation sphere d arity
    tri minimum i j chord previous next
  exact CoreTenTriangleContinuation.colourable G rotation sphere split d.fst
    (petal rotation d i) (petal rotation d j) shared (petal_adjacent rotation d i).ne
    (petal_adjacent rotation d j).ne chord.ne degrees coreBound parent size smaller

include sphere arity tri minimum degrees coreBound size smaller in
theorem colourable_or_chordless : G.Colorable 4 ∨
    ∀ i j : Fin (n + 5), G.Adj (petal rotation d i) (petal rotation d j) →
      j = i - 1 ∨ j = i + 1 := by
  by_cases pure : ∀ i j : Fin (n + 5), G.Adj (petal rotation d i) (petal rotation d j) →
      j = i - 1 ∨ j = i + 1
  · exact Or.inr pure
  · push Not at pure
    obtain ⟨i,j,chord,previous,next⟩ := pure
    exact Or.inl (colourable rotation sphere d arity tri minimum degrees coreBound parent
      size smaller i j chord previous next)

end
end FourColor.CoreTenWheelChordContinuation
