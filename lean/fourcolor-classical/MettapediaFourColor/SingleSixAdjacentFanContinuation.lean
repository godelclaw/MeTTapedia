import MettapediaFourColor.SingleSixAdjacentFanOddBudget
import MettapediaFourColor.NativeSimpleNormalization
import MettapediaFourColor.NativeTwoSeamContinuation

/-!
# The adjacent-tip fan supplies a strict admitted native continuation

For even core degree six, eight or ten, the actual operation has at most
twelve odd vertices outside its core. The retained six-valent tip becomes
degree four. Complete quotient labels supply upper six, remote minimum
five and simple off-core geometry. Actual two-star cleanup returns the
minimum-three recursive domain and preserves complete reconstruction.
The strict induction hypothesis remains explicit in this individual step.
-/
namespace FourColor.SingleSixAdjacentFanContinuation

open SimpleGraph Equiv Equiv.Perm Hypermap
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ReferenceRotationRealization
open ExceptionalOverlap
open SingleSixAdjacentFanNormalization (Form native)
open SingleSixAdjacentFanFrame (core)

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 2 * m + 6) (tri : Triangular rotation)
  (five : ∀ i : Fin (2 * m + 6), i ≠ 0 →
    G.degree (PuncturedStarReturns.rim rotation d (n := 2 * m + 1) i) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d (n := 2 * m + 1) 0) = 6)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (minimum : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)
  (few : m ≤ 2)
  {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
  (R : RotationSystem.{0, 0, 0} W F) (source_size : Nat.card G.Dart ≤ Nat.card R.D)
  (smaller : NativeTwoSeamContinuation.Smaller R)

include few source_size smaller in
theorem normalized_colour
    (N : Form rotation d cyclic arity tri five six sphere minimum degrees) (outer : N.Dart) :
    G.Colorable 4 := by
  let : Finite N.Dart := N.finite
  let : Fintype N.Dart := Fintype.ofFinite _
  let : DecidableEq N.Dart := N.decEq
  let S := native rotation d cyclic arity tri five six sphere minimum degrees N outer
  let c := core rotation d cyclic arity tri five six sphere minimum degrees N
  have budget : (NativeCoreParity.oddOutside S c).card ≤ 12 :=
    (SingleSixAdjacentFanOddBudget.budget rotation d cyclic arity tri
      five six sphere minimum degrees N outer).trans (by omega)
  rcases NativeSimpleNormalization.normalize S c
      (SingleSixAdjacentFanNormalization.geometry rotation d cyclic arity tri
        five six sphere minimum degrees N outer)
      (SingleSixAdjacentFanFrame.upper rotation d cyclic arity tri
        five six sphere minimum degrees N outer)
      (SingleSixAdjacentFanFrame.remote rotation d cyclic arity tri
        five six sphere minimum degrees N outer)
      budget
      (SingleSixAdjacentFanTips.low_neighbour rotation d cyclic arity tri
        five six sphere minimum degrees N outer)
      (SingleSixAdjacentFanFrame.away rotation d cyclic arity tri
        five six sphere minimum degrees N outer) with solved | normalized
  · exact SingleSixAdjacentFanNormalization.reconstruct rotation d cyclic arity tri
      five six sphere minimum degrees N outer solved.some
  · obtain ⟨next,_faithful⟩ := normalized
    have size : Nat.card next.map.D ≤ Nat.card S.D := by
      simpa only [Nat.card_eq_fintype_card] using NativeTwoNormalization.size_le S next
    have first : Nat.card S.D < Nat.card G.Dart :=
      SingleSixAdjacentFanNormalization.strict_darts rotation d cyclic arity tri
        five six sphere minimum degrees N
    have strict := size.trans_lt (first.trans_le source_size)
    have colour := smaller next.map next.core next.geometry next.minimum next.upper next.remote
      next.odd next.low strict
    obtain ⟨full,_⟩ := next.reconstruct colour.some
    exact SingleSixAdjacentFanNormalization.reconstruct rotation d cyclic arity tri
      five six sphere minimum degrees N outer full

include rotation cyclic arity tri five six sphere minimum degrees few source_size smaller in
theorem colourable : G.Colorable 4 := by
  rcases SingleSixAdjacentFanNormalization.supplied rotation d cyclic arity tri
      five six sphere minimum degrees with solved | supplied
  · exact solved
  · obtain ⟨N⟩ := supplied
    obtain ⟨outer,_⟩ := N.onto none
    exact normalized_colour rotation d cyclic arity tri five six sphere minimum degrees
      few R source_size smaller N outer

end
end FourColor.SingleSixAdjacentFanContinuation
