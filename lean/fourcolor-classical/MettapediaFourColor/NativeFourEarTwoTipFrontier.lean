import MettapediaFourColor.NativeFourEarMixedLink
import MettapediaFourColor.NativeFourEarMixedTips
import MettapediaFourColor.NativeMixedEarFrontier
import MettapediaFourColor.CoreTenWheelChordContinuation

/-!
# Actual four-ear parents supply a canonically ordered mixed two-tip wheel

The surviving two six-valent vertices are exactly the unmatched tips.
An actual outgoing dart starts the child rotation at the first one.
Proper rim chords close by the triangle continuation; otherwise the
deleted ears supply two even paths, with no assumption about their lengths
or preservation of an old index order. The child is an actual smaller
spherical map and its complete colourings reconstruct the parent.
Outer attachment independence and the next quotient's admission remain
separate obligations.
-/
namespace FourColor.NativeFourEarTwoTipFrontier

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply
open NativeTightEarInterface NativeFiveEarFanGeometry

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (remaining : NativeFanSaturatedFrontier.Residual R core)
  (odd : (NativeCoreParity.oddOutside R core).card = 12)
  (F : NativeEarBatch.Form R (threes R core))
  (four : (threes R core).card = 4)
  (smaller : NativeTwoSeamContinuation.Smaller R)

/-- An ordered actual source wheel with two even paths. This predicate
contains only the source geometry, degrees, order and strict size. -/
def Ordered : Prop :=
    ∃ rotation : Data (rotationPrimalGraph F.map),
    ∃ d : (rotationPrimalGraph F.map).Dart, ∃ j : Fin 10, ∃ k : ℕ,
      SphericalSixStarSupply.Sphere (rotationPrimalGraph F.map) rotation ∧
      d.fst = marker R core F ∧
      (rotationPrimalGraph F.map).degree d.fst = 10 ∧
      (∀ v, v ≠ d.fst → (rotationPrimalGraph F.map).degree v = 5 ∨
        (rotationPrimalGraph F.map).degree v = 6) ∧
      k ≤ 4 ∧ j.val = 2 * k + 1 ∧
      (rotationPrimalGraph F.map).degree (WheelNeighborhood.neighbor rotation d (0 : Fin 10))
        = 6 ∧
      (rotationPrimalGraph F.map).degree (WheelNeighborhood.neighbor rotation d j) = 6 ∧
      (∀ i : Fin 10, i ≠ 0 → i ≠ j →
        (rotationPrimalGraph F.map).degree (WheelNeighborhood.neighbor rotation d i) = 5) ∧
      (∀ i l : Fin 10,
        (rotationPrimalGraph F.map).Adj (WheelNeighborhood.neighbor rotation d i)
          (WheelNeighborhood.neighbor rotation d l) → l = i - 1 ∨ l = i + 1) ∧
      Nat.card (rotationPrimalGraph F.map).Dart < Nat.card R.D

include geometry remote remaining odd four smaller in
theorem supplied : (rotationPrimalGraph R).Colorable 4 ∨ Ordered R core F := by
  rcases NativeMixedEarFrontier.supplied R core geometry remote remaining odd F smaller with
      solved | mixed
  · exact Or.inl solved
  obtain ⟨a,b,nearA,nearB,different,sixA,sixB⟩ := mixed
  have cases := NativeFanSaturatedFrontier.remaining_cases R core geometry odd.le remaining
  have tips := NativeFourEarMixedTips.tips_eq R core geometry remote remaining.toSimple F
    cases.2.2.2 four a b different nearA nearB sixA sixB
  let faithful := SourceJointEarAbsorption.simple R (threes R core) F remaining.simple
  let G := rotationPrimalGraph F.map
  let rotation := NativeSimpleRealization.data F.map faithful
  have sphere := NativeSimpleRealization.sphere F.map faithful F.geometry
  have compare (v : F.Vertex) : G.degree v = degree F.map v :=
    (G.degree_instance_independent v _ _).trans (NativeSimpleRealization.degree F.map faithful v)
  let d : G.Dart := ⟨(marker R core F,a),nearA⟩
  have atCore : d.fst = marker R core F := rfl
  have first : WheelNeighborhood.neighbor rotation d (0 : Fin 10) = a := rfl
  have arity : G.degree d.fst = 10 := by
    rw [atCore,compare,NativeEarTriangleContinuation.core_degree R core remote F cases.2.2.2,
      four]
  have profile (v : F.Vertex) (away : v ≠ d.fst) : G.degree v = 5 ∨ G.degree v = 6 := by
    rw [compare]
    exact NativeTightEarBatch.outside_degrees R core geometry remaining.degrees remote
      remaining.isolated remaining.noShared F v away
  have minimum (v : F.Vertex) : 3 ≤ G.degree v := by
    by_cases same : v = d.fst
    · rw [same,arity]
      omega
    · rcases profile v same with five | six <;> omega
  have tri : ExceptionalOverlap.Triangular rotation :=
    EulerianDartGeometry.triangular rotation.toRotationSystem
      (EulerianSphere.ofSimple rotation sphere)
  have size : Nat.card G.Dart < Nat.card R.D := by
    have equal : Nat.card G.Dart = Nat.card F.map.D :=
      Nat.card_congr (NativeSimpleRealization.dartEquiv F.map faithful).symm
    have count := F.dart_count
    simp only [← Nat.card_eq_fintype_card] at count
    rw [four] at count
    omega
  rcases CoreTenWheelChordContinuation.colourable_or_chordless (n := 5)
      rotation sphere d arity tri minimum profile arity.le R size.le smaller with
      solved | pure
  · obtain ⟨whole,_⟩ := F.reconstruct solved.some
    exact Or.inl ⟨whole⟩
  · obtain ⟨j,second⟩ := WheelNeighborhood.covers rotation d sphere.cyclic arity nearB
    obtain ⟨k,bound,atSecond,_,_⟩ := NativeFourEarMixedLink.even_paths R core geometry
      remaining.toSimple F rotation d sphere.cyclic arity atCore pure a b different tips
      j first second
    refine Or.inr ⟨rotation,d,j,k,sphere,atCore,arity,profile,bound,atSecond,
      ?_,?_,?_,pure,size⟩
    · rw [first,compare]
      exact sixA
    · rw [second,compare]
      exact sixB
    · intro i notFirst notSecond
      rw [compare]
      apply NativeFourEarMixedTips.other_five R core geometry remote remaining.toSimple F
        cases.2.2.2 four a b different nearA nearB sixA sixB
      · exact WheelNeighborhood.adjacent rotation d i
      · intro same
        exact notFirst (WheelNeighborhood.neighbor_injective rotation d sphere.cyclic arity
          (by omega) (same.trans first.symm))
      · intro same
        exact notSecond (WheelNeighborhood.neighbor_injective rotation d sphere.cyclic arity
          (by omega) (same.trans second.symm))

end
end FourColor.NativeFourEarTwoTipFrontier
