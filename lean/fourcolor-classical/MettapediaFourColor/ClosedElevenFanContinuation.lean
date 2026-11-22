import MettapediaFourColor.ClosedElevenFanLowVertex
import MettapediaFourColor.NativeBoundedNormalization
import MettapediaFourColor.NativeTwoSeamContinuation

/-!
# The actual eleven-fan child is admitted by strict native induction

Geometry supplies the retained-hat quotient and its triangular normal
form. Source incidence accounting proves the twelve-odd bound, upper six,
remote minimum five and a low core neighbour. Two-star cleanup then returns
minimum three without increasing actual darts. Every resulting complete
colouring reconstructs the whole original source. The strict induction
hypothesis is explicit and is not discharged by this individual step.
-/
namespace FourColor.ClosedElevenFanContinuation

open SimpleGraph Equiv Equiv.Perm Hypermap PairedFanReconstruction ClosedPairedFanConstant
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ReferenceRotationRealization
open ExceptionalOverlap
open ClosedElevenFanNormalization (Form native core)

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 11) (tri : Triangular rotation)
  (five : ∀ i : Fin 11, G.degree (PuncturedStarReturns.rim rotation d (n := 6) i) = 5)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)
  {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
  (R : RotationSystem.{0, 0, 0} W F)
  (source_size : Nat.card G.Dart ≤ Nat.card R.D)
  (smaller : NativeTwoSeamContinuation.Smaller R)

include degrees source_size smaller in
theorem normalized_colour
    (N : Form rotation d cyclic arity tri five sphere low) (outer : N.Dart) :
    G.Colorable 4 := by
  let : Finite N.Dart := N.finite
  let : Fintype N.Dart := Fintype.ofFinite _
  let : DecidableEq N.Dart := N.decEq
  let S := native rotation d cyclic arity tri five sphere low N outer
  let c := core rotation d cyclic arity tri five sphere low degrees N
  rcases NativeBoundedNormalization.normalize S c
      (ClosedElevenFanNormalization.geometry rotation d cyclic arity tri five sphere low N outer)
      (ClosedElevenFanDegreeBounds.upper rotation d cyclic arity tri five sphere low
        degrees N outer)
      (ClosedElevenFanDegreeBounds.remote rotation d cyclic arity tri five sphere low
        degrees N outer)
      12 (by omega)
      (ClosedElevenFanOddBudget.budget rotation d cyclic arity tri five sphere low degrees N outer)
      (ClosedElevenFanLowVertex.low_neighbour rotation d cyclic arity tri five sphere low
        degrees N outer) with solved | normalized
  · exact ClosedElevenFanNormalization.reconstruct rotation d cyclic arity tri five sphere low
      degrees N outer solved.some
  · obtain ⟨next,budget⟩ := normalized
    have size : Nat.card next.map.D ≤ Nat.card S.D := by
      simpa only [Nat.card_eq_fintype_card] using NativeTwoNormalization.size_le S next
    have first : Nat.card S.D < Nat.card G.Dart :=
      ClosedElevenFanNormalization.strict_darts rotation d cyclic arity tri five sphere low
        degrees N
    have strict := size.trans_lt (first.trans_le source_size)
    have colour := smaller next.map next.core next.geometry next.minimum next.upper next.remote
      budget next.low strict
    obtain ⟨full,_⟩ := next.reconstruct colour.some
    exact ClosedElevenFanNormalization.reconstruct rotation d cyclic arity tri five sphere low
      degrees N outer full

include rotation cyclic arity tri five sphere low degrees source_size smaller in
theorem colourable : G.Colorable 4 := by
  rcases ClosedElevenFanNormalization.supplied rotation d cyclic arity tri five sphere low degrees
      with solved | supplied
  · exact solved
  · obtain ⟨N⟩ := supplied
    obtain ⟨outer,_⟩ := N.onto none
    exact normalized_colour rotation d cyclic arity tri five sphere low degrees
      R source_size smaller N outer

end
end FourColor.ClosedElevenFanContinuation
