import MettapediaFourColor.FiveRimTwelveContinuation
import MettapediaFourColor.NativeTightTwelveOccurrence

/-!
# The tight six-ear branch closes under strict native induction

The actual joint ear deletion supplies a simple twelve-wheel source.
Its connected annular boundary and joint parity account return an admitted
strictly smaller native map. The complete colouring then reconstructs both
the wheel and the original ear batch. No source induction hypothesis or
classical configuration certificate is used.
-/
namespace FourColor.NativeTightTwelveContinuation
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply
open NativeJointEarSupply NativeTightEarInterface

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
  (noPair : ∀ d ∈ marked R core, R.rho (R.rho d) ∉ marked R core)
  (tight : (NativeCoreParity.oddOutside R core).card = (threes R core).card + 6)
  (noShared : ¬ Shared R core) (away : NativeSimpleCore.Away R core)

include geometry degrees remote isolated noPair tight noShared away in
theorem supplied (six : (threes R core).card = 6)
    (smaller : NativeTwoSeamContinuation.Smaller R) : (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨F⟩ := NativeTightEarBatch.supplied R core geometry isolated
  let simple := NativeSimpleEarBatch.tight R core geometry degrees remote isolated noPair
    tight noShared away F
  let G := rotationPrimalGraph F.map
  let source := NativeSimpleRealization.data F.map simple
  let spherical := NativeSimpleRealization.sphere F.map simple F.geometry
  let marker := NativeTightEarBatch.marker R core F
  have compare (v : F.Vertex) : G.degree v = degree F.map v :=
    (G.degree_instance_independent v _ _).trans (NativeSimpleRealization.degree F.map simple v)
  obtain ⟨a,atMarker⟩ := EulerianSphere.vertex_surjective F.map F.geometry marker
  let d : G.Dart := NativeSimpleRealization.dartEquiv F.map simple a
  have atHub : d.fst = marker := atMarker
  have arity : G.degree d.fst = 12 := by
    rw [atHub,compare,NativeTightEarBatch.core_degree
      R core geometry degrees remote tight F,six]
  have profile (v : F.Vertex) (different : v ≠ d.fst) : G.degree v = 5 ∨ G.degree v = 6 := by
    rw [compare]
    have awayMarker : v ≠ marker := fun equal => different (equal.trans atHub.symm)
    exact NativeTightEarBatch.outside_degrees R core geometry degrees remote isolated
      noShared F v awayMarker
  have minimum (v : F.Vertex) : 5 ≤ G.degree v := by
    by_cases equal : v = d.fst
    · rw [equal,arity]; decide
    · rcases profile v equal with first | second <;> omega
  have five (i : Fin 12) : G.degree (PuncturedStarReturns.rim source d i) = 5 := by
    rw [compare]
    have edge := EvenWheelBoundaryReading.petal_adjacent source d i
    rw [atHub] at edge
    exact NativeTightEarBatch.neighbour_degree R core geometry degrees remote isolated
      noPair tight noShared F _ edge
  let tri : ExceptionalOverlap.Triangular source :=
    EulerianDartGeometry.triangular source.toRotationSystem
      (EulerianSphere.ofSimple source spherical)
  have strict : Nat.card source.toRotationSystem.D < Nat.card R.D := by
    calc
      _ = Nat.card F.map.D := Nat.card_congr
        (NativeSimpleRealization.dartEquiv F.map simple).symm
      _ < Nat.card R.D := NativeEarBatch.strict R (threes R core) F
        (Finset.card_pos.mp (by omega))
  have recursive : NativeTwoSeamContinuation.Smaller source.toRotationSystem := by
    intro W E' _ _ _ _ S next geom min upper far odd low size
    exact smaller S next geom min upper far odd low (size.trans strict)
  have colour := FiveRimTwelveContinuation.supplied source d spherical.cyclic arity tri
    five spherical minimum profile recursive
  obtain ⟨full,_⟩ := F.reconstruct colour.some
  exact ⟨full⟩

end
end FourColor.NativeTightTwelveContinuation
