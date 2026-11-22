import MettapediaFourColor.OddSingleSixContinuation
import MettapediaFourColor.NativeEvenEarWheelContinuation

/-!
# Odd native ear children with one six-valent neighbour close

The actual retained core-tip edge selects the cyclic start of the whole
odd fan. Uniform geometric supply, admitted strict quotient and shared
exterior reconstruction colour the entire ear child and restore its
parent. The strict native induction hypothesis remains explicit.
-/
namespace FourColor.NativeOddEarSingleSixContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply
open NativeTightEarInterface

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
    (rotationPrimalGraph R).Adj v w → degree R w = 6)
  (noShared : ¬ Shared R core) (F : NativeEarBatch.Form R (threes R core))

include geometry degrees remote isolated noShared in
theorem colourable (simple : NativeSimpleCore.Simple R)
    (old : degree R core = 2 * (threes R core).card + 6)
    (odd : Odd (threes R core).card) (few : (threes R core).card ≤ 4)
    (tip : F.Vertex)
    (near : (rotationPrimalGraph F.map).Adj (NativeTightEarBatch.marker R core F) tip)
    (atSix : degree F.map tip = 6)
    (others : ∀ v, (rotationPrimalGraph F.map).Adj (NativeTightEarBatch.marker R core F) v →
      v ≠ tip → degree F.map v = 5)
    (smaller : NativeTwoSeamContinuation.Smaller R) :
    (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨m,count⟩ := odd
  let faithful := SourceJointEarAbsorption.simple R (threes R core) F simple
  let G := rotationPrimalGraph F.map
  let source := NativeSimpleRealization.data F.map faithful
  have sphere := NativeSimpleRealization.sphere F.map faithful F.geometry
  have compare (v : F.Vertex) : G.degree v = degree F.map v :=
    (G.degree_instance_independent v _ _).trans (NativeSimpleRealization.degree F.map faithful v)
  let c := NativeTightEarBatch.marker R core F
  let d : G.Dart := ⟨(c,tip),near⟩
  have arity : G.degree d.fst = 2 * (m + 1) + 5 := by
    change G.degree c = _
    rw [compare,NativeEarTriangleContinuation.core_degree R core remote F old]
    omega
  have profile (v : F.Vertex) (away : v ≠ d.fst) : G.degree v = 5 ∨ G.degree v = 6 := by
    rw [compare]
    exact NativeTightEarBatch.outside_degrees R core geometry degrees remote isolated noShared
      F v away
  have minimum (v : F.Vertex) : 5 ≤ G.degree v := by
    by_cases same : v = d.fst
    · rw [same,arity]
      omega
    · rcases profile v same with first | second <;> omega
  have six : G.degree (PuncturedStarReturns.rim source d (n := 2 * (m + 1)) 0) = 6 := by
    change G.degree tip = 6
    rw [compare,atSix]
  have five (i : Fin (2 * (m + 1) + 5)) (away : i ≠ 0) :
      G.degree (PuncturedStarReturns.rim source d (n := 2 * (m + 1)) i) = 5 := by
    rw [compare]
    apply others
    · exact EvenWheelBoundaryReading.petal_adjacent source d i
    · intro equal
      have zero : WheelNeighborhood.neighbor source d (0 : Fin (2 * (m + 1) + 5)) = tip := rfl
      have index := WheelNeighborhood.neighbor_injective source d sphere.cyclic arity
        (by omega) (equal.trans zero.symm)
      exact away index
  have tri : ExceptionalOverlap.Triangular source :=
    EulerianDartGeometry.triangular source.toRotationSystem (EulerianSphere.ofSimple source sphere)
  have size : Nat.card G.Dart ≤ Nat.card R.D := by
    have equal : Nat.card G.Dart = Nat.card F.map.D :=
      Nat.card_congr (NativeSimpleRealization.dartEquiv F.map faithful).symm
    have decrease := F.dart_count
    simp only [← Nat.card_eq_fintype_card] at decrease
    omega
  have colour := OddSingleSixContinuation.colourable source d sphere.cyclic arity tri
    five six sphere minimum profile (by omega : 1 ≤ m + 1)
    (by omega : m + 1 ≤ 3) R size smaller
  obtain ⟨full,_⟩ := F.reconstruct colour.some
  exact ⟨full⟩

end
end FourColor.NativeOddEarSingleSixContinuation
