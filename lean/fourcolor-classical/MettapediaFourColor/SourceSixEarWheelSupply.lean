import MettapediaFourColor.SourceSixEarWheelPentagons
import MettapediaFourColor.NativeTightTwelveOccurrence

/-!
# Actual tight six-ear geometry supplies the pentagon-retaining wheel

The native geometric supplier constructs the batch and the twelve-wheel.
Its hub is identified with the retained marker from actual degree counts.
The whole original source interpretation then supplies six original
pentagons in the absorbed region and at least seven original vertices.
The existing operation retains strict darts and reconstruction from a
complete quotient colouring. No recursive colouring is an input.
-/
namespace FourColor.SourceSixEarWheelSupply

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply
open NativeJointEarSupply NativeTightEarInterface

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

private theorem hub_degree {W : Type} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (P : MatchedWheelOccurrence.Data H) : H.degree P.hub = P.n + 2 := by
  have same : H.neighborFinset P.hub = Finset.univ.image P.petal := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset,Finset.mem_image,Finset.mem_univ,true_and]
    exact P.hub_adj v
  rw [← SimpleGraph.card_neighborFinset_eq_degree,same,
    Finset.card_image_of_injective _ P.petal_injective]
  simp only [Finset.card_univ,Fintype.card_fin]

variable {X V E : Type} [Fintype X] [DecidableEq X]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph X} [DecidableRel G.Adj]
  (originalRotation : Data G)
  (sourceSphere : SphericalSixStarSupply.Sphere G originalRotation)
  (originalDegrees : ∀ x, G.degree x = 5 ∨ G.degree x = 6)
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
    (rotationPrimalGraph R).Adj v w → degree R w = 6)
  (noPair : ∀ d ∈ marked R core, R.rho (R.rho d) ∉ marked R core)
  (tight : (NativeCoreParity.oddOutside R core).card = (threes R core).card + 6)
  (noShared : ¬ Shared R core) (away : NativeSimpleCore.Away R core)
  (q : X → V) (A : OriginalLowOddAncestry.Data G R core)
  (readback : ∀ v, v ≠ core → q (A.vertex v) = v)
  (onto : Function.Surjective q) (observed : G.map q = rotationPrimalGraph R)
  (single : SourceConnectedFibres.SingleCore q core)
  (fibres : SourceConnectedFibres.Connected G q)

include sourceSphere originalDegrees geometry degrees remote isolated noPair tight noShared away
  readback onto observed single fibres in
theorem supplied (six : (threes R core).card = 6) :
    ∃ F : NativeEarBatch.Form R (threes R core),
    ∃ P : MatchedWheelOccurrence.Data (rotationPrimalGraph F.map),
      P.hub = SourceJointEarAbsorption.marker R (threes R core) F core
        (SourceJointEarColouring.core_kept R core) ∧
      P.n + 2 = 12 ∧ (∀ i, (rotationPrimalGraph F.map).degree (P.petal i) = 5) ∧
      (Finset.univ.image P.free).card ≤ 6 ∧
      6 ≤ (SourceCollapsedRegionAccount.pentagons (G := G)
        (SourceJointEarAbsorption.project R (threes R core) F core
          (SourceJointEarColouring.core_kept R core) ∘ q)
        (SourceJointEarAbsorption.marker R (threes R core) F core
          (SourceJointEarColouring.core_kept R core))).card ∧
      7 ≤ Nat.card {x //
        (SourceJointEarAbsorption.project R (threes R core) F core
          (SourceJointEarColouring.core_kept R core) ∘ q) x =
        SourceJointEarAbsorption.marker R (threes R core) F core
          (SourceJointEarColouring.core_kept R core)} ∧
      Nat.card {e : (rotationPrimalGraph F.map).Dart //
        QuotientDartGeometry.keep (CoreWheelRemote.quotient P) e} < Nat.card R.D ∧
      ∀ C : (CoreWheelRemote.graph P).Coloring (Fin 4),
        ∃ full : (rotationPrimalGraph R).Coloring (Fin 4), ∀ v,
          (∀ j, v ≠ P.petal j) → full (F.vertexMap v) = C (CoreWheelRemote.quotient P v) := by
  obtain ⟨F,P,width,petals,free,strict,restore⟩ :=
    NativeTightTwelveOccurrence.supplied R core geometry degrees remote isolated noPair tight
      noShared away six
  have originalSimple : NativeSimpleCore.Simple R := by
    apply NativeSimpleCore.simple_of_core R core away
    rcases NativeTightEarInterface.supplied R core geometry isolated degrees remote noPair tight
        with bad | done
    · exact (noShared bad).elim
    · exact done
  let simple := NativeSimpleEarBatch.tight R core geometry degrees remote isolated noPair
    tight noShared away F
  let c := SourceJointEarAbsorption.marker R (threes R core) F core
    (SourceJointEarColouring.core_kept R core)
  have markerEq : c = NativeTightEarBatch.marker R core F := by
    apply F.vertexInjective
    exact (SourceJointEarAbsorption.marker_value R (threes R core) F core
      (SourceJointEarColouring.core_kept R core)).trans
        (NativeTightEarBatch.marker_value R core F).symm
  have atHub : P.hub = c := by
    by_contra different
    have native : degree F.map P.hub = 5 ∨ degree F.map P.hub = 6 :=
      NativeTightEarBatch.outside_degrees R core geometry degrees remote isolated noShared F
        P.hub (by rwa [← markerEq])
    have compare : (rotationPrimalGraph F.map).degree P.hub = degree F.map P.hub :=
      ((rotationPrimalGraph F.map).degree_instance_independent P.hub _ _).trans
        (NativeSimpleRealization.degree F.map simple P.hub)
    have actual := hub_degree (rotationPrimalGraph F.map) P
    rw [width,compare] at actual
    omega
  have near : ∀ v ∈ threes R core, (rotationPrimalGraph R).Adj core v := by
    intro v member
    obtain ⟨different,three⟩ := (Finset.mem_filter.mp member).2
    by_contra far
    have lower := remote v different far
    omega
  have independent : ∀ u ∈ threes R core, ∀ v ∈ threes R core,
      ¬ (rotationPrimalGraph R).Adj u v := by
    intro u first v second edge
    obtain ⟨different,three⟩ := (Finset.mem_filter.mp first).2
    obtain ⟨otherAway,otherThree⟩ := (Finset.mem_filter.mp second).2
    have high := isolated u different three v otherAway edge
    omega
  have full : (NativeCoreParity.oddOutside R core).card = 12 := by omega
  have balance : degree R core = 2 * (threes R core).card + 6 := by
    have count := NativeTightEarPacking.core_degree R core geometry degrees tight
    omega
  exact ⟨F,P,atHub,width,petals,free,
    SourceSixEarWheelPentagons.after_ears originalRotation sourceSphere originalDegrees R core
      geometry degrees q A readback originalSimple onto observed single fibres near independent
      full balance six F,
    SourceSixEarWheelPentagons.large_after_ears R core q A readback onto six F,
    strict,restore⟩

end
end FourColor.SourceSixEarWheelSupply
