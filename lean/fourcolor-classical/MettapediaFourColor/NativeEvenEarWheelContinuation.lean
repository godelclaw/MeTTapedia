import MettapediaFourColor.FiveRimEvenContinuation
import MettapediaFourColor.NativeEarTriangleContinuation

/-!
# Actual even ear children consume the whole all-five wheel

The complete joint ear child has an even core of degree at most twelve.
When its actual rim is all five-valent, the uniform whole-wheel operation
supplies an admitted strict quotient. A complete child colouring restores
the entire wheel and then the original ear batch. No retained-tip
contraction or favourable boundary colouring is needed.
-/
namespace FourColor.NativeEvenEarWheelContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor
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

local notation "c" => NativeTightEarBatch.marker R core F

include geometry degrees remote isolated noShared in
theorem colourable (simple : NativeSimpleCore.Simple R)
    (old : degree R core = 2 * (threes R core).card + 6)
    (even : Even (threes R core).card) (few : (threes R core).card ≤ 6)
    (rimFive : ∀ v, (rotationPrimalGraph F.map).Adj (NativeTightEarBatch.marker R core F) v →
      degree F.map v = 5)
    (smaller : NativeTwoSeamContinuation.Smaller R) :
    (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨m,count⟩ := even
  let faithful := SourceJointEarAbsorption.simple R (threes R core) F simple
  let G := rotationPrimalGraph F.map
  let source := NativeSimpleRealization.data F.map faithful
  have sphere := NativeSimpleRealization.sphere F.map faithful F.geometry
  have compare (v : F.Vertex) : G.degree v = degree F.map v :=
    (G.degree_instance_independent v _ _).trans (NativeSimpleRealization.degree F.map faithful v)
  obtain ⟨x,atCore⟩ := EulerianSphere.vertex_surjective F.map F.geometry c
  let d : G.Dart := NativeSimpleRealization.dartEquiv F.map faithful x
  have atHub : d.fst = c := atCore
  have arity : G.degree d.fst = 2 * m + 6 := by
    rw [atHub,compare,NativeEarTriangleContinuation.core_degree R core remote F old]
    omega
  have profile (v : F.Vertex) (away : v ≠ d.fst) : G.degree v = 5 ∨ G.degree v = 6 := by
    rw [compare]
    exact NativeTightEarBatch.outside_degrees R core geometry degrees remote isolated noShared F
      v (fun same => away (same.trans atHub.symm))
  have minimum (v : F.Vertex) : 5 ≤ G.degree v := by
    by_cases same : v = d.fst
    · rw [same,arity]
      omega
    · rcases profile v same with first | second <;> omega
  have five (i : Fin (2 * m + 6)) :
      G.degree (PuncturedStarReturns.rim source d (n := 2 * m + 1) i) = 5 := by
    rw [compare]
    apply rimFive
    have edge := EvenWheelBoundaryReading.petal_adjacent source d i
    simpa only [atHub] using edge
  have tri : ExceptionalOverlap.Triangular source :=
    EulerianDartGeometry.triangular source.toRotationSystem (EulerianSphere.ofSimple source sphere)
  have size : Nat.card G.Dart ≤ Nat.card R.D := by
    have equal : Nat.card G.Dart = Nat.card F.map.D :=
      Nat.card_congr (NativeSimpleRealization.dartEquiv F.map faithful).symm
    have decrease := F.dart_count
    simp only [← Nat.card_eq_fintype_card] at decrease
    omega
  have colour := FiveRimEvenContinuation.colourable source d sphere.cyclic arity tri five
    sphere minimum profile (by omega : m ≤ 3) R size smaller
  obtain ⟨full,_⟩ := F.reconstruct colour.some
  exact ⟨full⟩

end
end FourColor.NativeEvenEarWheelContinuation
