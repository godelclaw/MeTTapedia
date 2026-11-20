import MettapediaFourColor.CoherentThetaRepair
import MettapediaFourColor.SingleClusterCarrier
import MettapediaFourColor.QuotientDartColoring

/-!
# A faithful planar carrier for the theta with coupled ports

Connected cluster and exterior geometry supplies one actual planar
quotient. Its complete dart colouring descends to the literal graph
quotient and reconstructs all active vertices jointly, with strict actual
dart descent. A degree-restricted induction still needs its own normalized
admission theorem; planarity alone is not that theorem.
-/
namespace FourColor.CoherentThetaCarrierRepair
open SimpleGraph CoherentThetaOccurrence
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation ExceptionalOverlap

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] (R : SimpleGraphDartRotation.Data G) (tri : Triangular R)
  (sphere : SphericalSixStarSupply.Sphere G R) {q : ℕ} (P : CoherentThetaOccurrence.Data G q)
  (exterior : (G.induce P.clusterᶜ).Connected)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem crosses : ∃ v ∈ P.cluster, ∃ w ∉ P.cluster, G.Adj v w := by
  obtain ⟨v, inside, edge⟩ := P.outside_attached 0
  exact ⟨v, inside, P.outside 0, P.outside_cluster 0, edge⟩

include sphere exterior in
theorem planar_and_faithful :
    (QuotientDartGeometry.carrier R tri P.quotient).Planar ∧
      ∀ a b : {d : G.Dart // QuotientDartGeometry.keep P.quotient d},
        (QuotientDartGeometry.carrier R tri P.quotient).CNode a b ↔
          P.quotient a.val.fst = P.quotient b.val.fst :=
  SingleClusterCarrier.planar_and_faithful R tri sphere P.cluster
    P.connected exterior (crosses P)

include sphere exterior in
theorem reconstruct (k : {d : G.Dart // QuotientDartGeometry.keep P.quotient d} → Color)
    (proper : (QuotientDartGeometry.carrier R tri P.quotient).GraphColoring k) :
    ∃ C : P.source.Coloring Color, ∃ full : G.Coloring Color,
      (∀ d, C (P.quotient d.val.fst) = k d) ∧
      (∀ v, v ∉ P.active → full v = C (P.quotient v)) := by
  have faithful := (planar_and_faithful R tri sphere P exterior).2
  let C := QuotientDartColoring.coloring R tri P.quotient
    (SingleClusterCarrier.label_surjective R sphere P.cluster (crosses P))
    (fun a b same => (faithful a b).mpr same) k proper
  obtain ⟨full, unchanged⟩ := CoherentThetaRepair.reconstruct P C
  exact ⟨C, full, fun d => QuotientDartColoring.coloring_dart R tri P.quotient
    _ _ k proper d, unchanged⟩

include sphere exterior in
theorem smaller_admissible :
    Hypermap.PlanarBridgelessPlainPrecubic
      (QuotientDartGeometry.carrier R tri P.quotient).dual ∧
      Nat.card {d : G.Dart // QuotientDartGeometry.keep P.quotient d} < Nat.card G.Dart := by
  have planar := (planar_and_faithful R tri sphere P exterior).1
  exact ⟨⟨⟨⟨(Hypermap.planar_dual _).mpr planar,
    (Hypermap.bridgeless_dual _).mpr (QuotientDartGeometry.loopless _ _ _)⟩,
      (Hypermap.plain_dual _).mpr (QuotientDartGeometry.plain _ _ _)⟩,
        QuotientDartGeometry.dual_precubic _ _ _⟩, P.strict_darts⟩

end
end FourColor.CoherentThetaCarrierRepair
