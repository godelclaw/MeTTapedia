import MettapediaFourColor.FiveRimTwelveWheel
import MettapediaFourColor.NativeSimpleEarBatch
import MettapediaFourColor.NativeSimpleRealization

/-!
# Tight six-ear geometry supplies the actual joint twelve-wheel

The joint ear deletion has a faithful simple spherical realization.
Its twelve-valent core has only five-valent neighbours. The two native
disk readings supply a matched wheel without a global short-cycle
filling assumption. A complete quotient colouring reconstructs the
whole source, and retained actual darts strictly decrease before the batch.
The normalized quotient's recursive admission remains separate.
-/
namespace FourColor.NativeTightTwelveOccurrence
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
theorem supplied (six : (threes R core).card = 6) :
    ∃ F : NativeEarBatch.Form R (threes R core),
    ∃ P : MatchedWheelOccurrence.Data (rotationPrimalGraph F.map),
      P.n + 2 = 12 ∧ (∀ i, (rotationPrimalGraph F.map).degree (P.petal i) = 5) ∧
      (Finset.univ.image P.free).card ≤ 6 ∧
      Nat.card {e : (rotationPrimalGraph F.map).Dart //
        QuotientDartGeometry.keep (CoreWheelRemote.quotient P) e} < Nat.card R.D ∧
      ∀ C : (CoreWheelRemote.graph P).Coloring (Fin 4),
        ∃ full : (rotationPrimalGraph R).Coloring (Fin 4), ∀ v,
          (∀ j, v ≠ P.petal j) → full (F.vertexMap v) = C (CoreWheelRemote.quotient P v) := by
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
    have awayMarker : v ≠ marker := by
      intro equal
      exact different (equal.trans atHub.symm)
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
  let P := FiveRimTwelveWheel.occurrence source d spherical.cyclic arity tri five
    spherical minimum profile
  have strict : Nat.card {e : G.Dart // QuotientDartGeometry.keep
      (CoreWheelRemote.quotient P) e} < Nat.card R.D := by
    calc
      _ < Nat.card G.Dart := FiveRimTwelveWheel.strict_retained_darts source d spherical.cyclic
        arity tri five spherical minimum profile
      _ = Nat.card F.map.D := Nat.card_congr
        (NativeSimpleRealization.dartEquiv F.map simple).symm
      _ < Nat.card R.D := NativeEarBatch.strict R (threes R core) F
        (Finset.card_pos.mp (by omega))
  refine ⟨F,P,rfl,?_,?_,strict,?_⟩
  · exact FiveRimTwelveWheel.petals_five source d spherical.cyclic arity tri five
      spherical minimum profile
  · exact FiveRimTwelveWheel.free_card source d spherical.cyclic arity tri five
      spherical minimum profile
  · intro C
    let e : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)
    let small := (CoreWheelRemote.graph P).recolorOfEmbedding e.symm.toEmbedding C
    obtain ⟨whole,kept⟩ := FiveRimTwelveWheel.reconstruct source d spherical.cyclic
      arity tri five spherical minimum profile small
    let restored := G.recolorOfEmbedding e.toEmbedding whole
    obtain ⟨full,unchanged⟩ := F.reconstruct restored
    refine ⟨full,?_⟩
    intro v outside
    rw [unchanged]
    change e (whole v) = C (CoreWheelRemote.quotient P v)
    rw [kept v outside]
    exact e.apply_symm_apply _

end
end FourColor.NativeTightTwelveOccurrence
