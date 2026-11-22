import MettapediaFourColor.ClosedElevenFanContinuation
import MettapediaFourColor.NativeFiveEarFanLink

/-!
# Five-ear deletion consumes the retained-hat eleven-fan law

For the actual joint ear child, an all-five core link supplies the entire
source geometry of the eleven-fan normalization. The admitted strict
native child reconstructs that source, and the shared ear reconstruction
then colours the complete parent. Otherwise an actual six-valent core
neighbour remains. This is a geometric branch distinction, not a choice
of a favourable colouring or an assertion of universal induction closure.
-/
namespace FourColor.NativeFiveEarRetainedHatContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply
open NativeFiveEarFanGeometry

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (remaining : NativeSimpleSaturatedFrontier.Residual R core)
  (odd : (NativeCoreParity.oddOutside R core).card = 12)
  (five : (threes R core).card = 5)
  (F : NativeEarBatch.Form R (threes R core))
  (smaller : NativeTwoSeamContinuation.Smaller R)

include geometry remote remaining odd five smaller in
theorem all_five
    (rimFive : ∀ v, (rotationPrimalGraph F.map).Adj (marker R core F) v →
      degree F.map v = 5) : (rotationPrimalGraph R).Colorable 4 := by
  let simple := NativeFiveEarFanGeometry.simple R core remaining F
  let G := rotationPrimalGraph F.map
  let rotation := NativeSimpleRealization.data F.map simple
  let sphere := NativeSimpleRealization.sphere F.map simple F.geometry
  have compare (v : F.Vertex) : G.degree v = degree F.map v :=
    (G.degree_instance_independent v _ _).trans (NativeSimpleRealization.degree F.map simple v)
  obtain ⟨a,atMarker⟩ := EulerianSphere.vertex_surjective F.map F.geometry (marker R core F)
  let d : G.Dart := NativeSimpleRealization.dartEquiv F.map simple a
  have source : d.fst = marker R core F := atMarker
  have arity : G.degree d.fst = 11 := by
    rw [source,compare]
    exact NativeFiveEarFanGeometry.core_degree R core geometry remote remaining odd five F
  have tri : ExceptionalOverlap.Triangular rotation := by
    intro x
    exact EulerianDartGeometry.triangular rotation.toRotationSystem
      (EulerianSphere.ofSimple rotation sphere) x
  have petals : ∀ i : Fin 11,
      G.degree (PuncturedStarReturns.rim rotation d (n := 6) i) = 5 := by
    intro i
    rw [compare]
    apply rimFive
    have edge := EvenWheelBoundaryReading.petal_adjacent rotation d (n := 6) i
    simpa only [source] using edge
  have profile : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6 := by
    intro v away
    rw [compare]
    apply NativeTightEarBatch.outside_degrees R core geometry remaining.degrees remote
      remaining.isolated remaining.noShared F v
    exact fun same => away (same.trans source.symm)
  have low : ∀ v, 5 ≤ G.degree v := by
    intro v
    by_cases atCore : v = d.fst
    · rw [atCore,arity]
      omega
    · rcases profile v atCore with first | second <;> omega
  have size : Nat.card G.Dart ≤ Nat.card R.D := by
    have equal := Nat.card_congr (NativeSimpleRealization.dartEquiv F.map simple).symm
    have strict := NativeEarBatch.strict R (threes R core) F
      (Finset.card_pos.mp (by omega : 0 < (threes R core).card))
    exact equal.le.trans strict.le
  have child := ClosedElevenFanContinuation.colourable rotation d sphere.cyclic arity tri
    petals sphere low profile R size smaller
  obtain ⟨full,_⟩ := F.reconstruct child.some
  exact ⟨full⟩

include geometry remote remaining odd five smaller in
theorem colourable_or_six : (rotationPrimalGraph R).Colorable 4 ∨
    ∃ v : F.Vertex, (rotationPrimalGraph F.map).Adj (marker R core F) v ∧
      degree F.map v = 6 := by
  by_cases allFive : ∀ v, (rotationPrimalGraph F.map).Adj (marker R core F) v →
      degree F.map v = 5
  · exact Or.inl (all_five R core geometry remote remaining odd five F smaller allFive)
  · push Not at allFive
    obtain ⟨v,edge,notFive⟩ := allFive
    have profile := NativeTightEarBatch.outside_degrees R core geometry remaining.degrees
      remote remaining.isolated remaining.noShared F v edge.ne.symm
    exact Or.inr ⟨v,edge,profile.resolve_left notFive⟩

end
end FourColor.NativeFiveEarRetainedHatContinuation
