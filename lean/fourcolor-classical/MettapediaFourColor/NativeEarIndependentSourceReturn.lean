import MettapediaFourColor.NativeFiveSixSimple
import MettapediaFourColor.NativeTightEarBatch
import MettapediaFourColor.NativeSourceReturnFrontier

/-!
# Joint ear deletion returns an actual simple five/six source

When deleting all isolated ears leaves core degree five or six, every
surviving degree is five or six. Parallel-edge exclusion makes the returned
sphere simple without native recursive colouring. Actual dart descent and
one complete field supply the original-source induction consumer.
-/
namespace FourColor.NativeEarIndependentSourceReturn

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply
open NativeJointEarSupply NativeTightEarInterface

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
    (rotationPrimalGraph R).Adj v w → degree R w = 6)
  (noShared : ¬ Shared R core)

include geometry degrees remote isolated noShared in
theorem supplied (positive : (threes R core).Nonempty)
    (coreAfter : degree R core = (threes R core).card + 5 ∨
      degree R core = (threes R core).card + 6) :
    ∃ F : NativeEarBatch.Form R (threes R core),
      ∃ simple : NativeSimpleCore.Simple F.map,
      let G := rotationPrimalGraph F.map
      let source := NativeSimpleRealization.data F.map simple
      SphericalSixStarSupply.Sphere G source ∧
        (∀ v, G.degree v = 5 ∨ G.degree v = 6) ∧
        Nat.card G.Dart < Nat.card R.D ∧
        ∀ colour : G.Coloring (Fin 4), ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
          ∀ v, full (F.vertexMap v) = colour v := by
  obtain ⟨F⟩ := NativeTightEarBatch.supplied R core geometry isolated
  let C := NativeTightEarBatch.marker R core F
  have coreBalance := F.degree_balance C
  rw [NativeTightEarBatch.marker_value] at coreBalance
  have all : (threes R core).filter (fun u => (rotationPrimalGraph R).Adj u core) =
      threes R core := by
    apply Finset.filter_eq_self.mpr
    intro v member
    obtain ⟨away,three⟩ := (Finset.mem_filter.mp member).2
    exact (NativeTightEarPacking.near R core remote v away three).symm
  rw [all] at coreBalance
  have profile (v : F.Vertex) : degree F.map v = 5 ∨ degree F.map v = 6 := by
    by_cases same : v = C
    · rw [same]
      omega
    · exact NativeTightEarBatch.outside_degrees R core geometry degrees remote isolated
        noShared F v same
  have simple := NativeFiveSixSimple.simple F.map F.geometry profile
  refine ⟨F,simple,NativeSimpleRealization.sphere F.map simple F.geometry,?_,?_,F.reconstruct⟩
  · intro v
    have compare : (rotationPrimalGraph F.map).degree v = degree F.map v :=
      ((rotationPrimalGraph F.map).degree_instance_independent v _ _).trans
        (NativeSimpleRealization.degree F.map simple v)
    rw [compare]
    exact profile v
  · exact (Nat.card_congr (NativeSimpleRealization.dartEquiv F.map simple).symm).trans_lt
      (NativeEarBatch.strict R (threes R core) F positive)

include geometry degrees remote isolated noShared in
theorem closed (positive : (threes R core).Nonempty)
    (coreAfter : degree R core = (threes R core).card + 5 ∨
      degree R core = (threes R core).card + 6)
    (sources : NativeSourceReturnFrontier.SourceSmaller R) :
    (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨F,simple,sphere,profile,strict,reconstruct⟩ :=
    supplied R core geometry degrees remote isolated noShared positive coreAfter
  have colour : (rotationPrimalGraph F.map).Colorable 4 :=
    sources (rotationPrimalGraph F.map) (NativeSimpleRealization.data F.map simple)
      sphere profile strict
  obtain ⟨whole,_⟩ := reconstruct colour.some
  exact ⟨whole⟩

include geometry degrees remote isolated noShared in
theorem three_ears_nine_odd (ears : (threes R core).card = 3)
    (odd : (NativeCoreParity.oddOutside R core).card = 9)
    (sources : NativeSourceReturnFrontier.SourceSmaller R) :
    (rotationPrimalGraph R).Colorable 4 := by
  have balance := NativeThreeFringeSupply.curvature_balance R core geometry degrees
  have positive := Finset.card_pos.mp (show 0 < (threes R core).card by omega)
  apply closed R core geometry degrees remote isolated noShared positive _ sources
  omega

include geometry degrees remote isolated noShared in
theorem two_ears_nine_or_ten_odd (ears : (threes R core).card = 2)
    (odd : (NativeCoreParity.oddOutside R core).card = 9 ∨
      (NativeCoreParity.oddOutside R core).card = 10)
    (sources : NativeSourceReturnFrontier.SourceSmaller R) :
    (rotationPrimalGraph R).Colorable 4 := by
  have balance := NativeThreeFringeSupply.curvature_balance R core geometry degrees
  have positive := Finset.card_pos.mp (show 0 < (threes R core).card by omega)
  apply closed R core geometry degrees remote isolated noShared positive _ sources
  omega

end
end FourColor.NativeEarIndependentSourceReturn
