import MettapediaFourColor.OddSingleSixOddBudget
import MettapediaFourColor.NativeSimpleNormalization
import MettapediaFourColor.NativeTwoSeamContinuation

/-!
# Odd single-six wheels supply admitted strict native continuations

The geometric quotient and complete joint reconstruction work at every
odd width at least five. At widths seven/nine/eleven, the proved odd
budget is at most twelve. Actual low-degree cleanup returns the native
recursive domain with strict source darts and whole-source reconstruction.
The strict induction hypothesis is explicit in this individual step.
-/
namespace FourColor.OddSingleSixContinuation

open SimpleGraph Equiv Equiv.Perm Hypermap PairedFanReconstruction ClosedPairedFanConstant
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ReferenceRotationRealization
open ExceptionalOverlap
open OddSingleSixNormalization (Form native core)

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 2 * m + 5) (tri : Triangular rotation)
  (five : ∀ i : Fin (2 * m + 5), i ≠ 0 → G.degree (PuncturedStarReturns.rim rotation d i) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d (n := 2 * m) 0) = 6)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)
  (positive : 1 ≤ m) (few : m ≤ 3)
  {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
  (R : RotationSystem.{0, 0, 0} W F)
  (source_size : Nat.card G.Dart ≤ Nat.card R.D)
  (smaller : NativeTwoSeamContinuation.Smaller R)

include degrees positive few source_size smaller in
theorem normalized_colour
    (N : Form rotation d cyclic arity tri five six sphere low) (outer : N.Dart) :
    G.Colorable 4 := by
  let : Finite N.Dart := N.finite
  let : Fintype N.Dart := Fintype.ofFinite _
  let : DecidableEq N.Dart := N.decEq
  let S := native rotation d cyclic arity tri five six sphere low N outer
  let c := core rotation d cyclic arity tri five six sphere low degrees N
  have oddBudget := OddSingleSixOddBudget.budget rotation d cyclic arity tri
    five six sphere low degrees N positive outer
  rcases NativeSimpleNormalization.normalize S c
      (OddSingleSixNormalization.geometry rotation d cyclic arity tri five six sphere low N outer)
      (OddSingleSixDegreeBounds.upper rotation d cyclic arity tri five six sphere low
        degrees N outer)
      (OddSingleSixDegreeBounds.remote rotation d cyclic arity tri five six sphere low
        degrees N outer)
      (oddBudget.trans (by omega))
      (OddSingleSixTipDegree.low_neighbour rotation d cyclic arity tri five six sphere low
        degrees N outer)
      (OddSingleSixDegreeBounds.away rotation d cyclic arity tri five six sphere low
        degrees N outer) with solved | normalized
  · exact OddSingleSixNormalization.reconstruct rotation d cyclic arity tri five six sphere low
      degrees N outer solved.some
  · obtain ⟨next,_faithful⟩ := normalized
    have size : Nat.card next.map.D ≤ Nat.card S.D := by
      simpa only [Nat.card_eq_fintype_card] using NativeTwoNormalization.size_le S next
    have first : Nat.card S.D < Nat.card G.Dart :=
      OddSingleSixNormalization.strict_darts rotation d cyclic arity tri five six sphere low N
    have strict := size.trans_lt (first.trans_le source_size)
    have colour := smaller next.map next.core next.geometry next.minimum next.upper next.remote
      next.odd next.low strict
    obtain ⟨full,_⟩ := next.reconstruct colour.some
    exact OddSingleSixNormalization.reconstruct rotation d cyclic arity tri five six sphere low
      degrees N outer full

include rotation cyclic arity tri five six sphere low degrees positive few source_size smaller in
theorem colourable : G.Colorable 4 := by
  rcases OddSingleSixNormalization.supplied rotation d cyclic arity tri five six sphere low degrees
      with solved | supplied
  · exact solved
  · obtain ⟨N⟩ := supplied
    obtain ⟨outer,_⟩ := N.onto none
    exact normalized_colour rotation d cyclic arity tri five six sphere low degrees
      positive few R source_size smaller N outer

end
end FourColor.OddSingleSixContinuation
