import MettapediaFourColor.PairedTerminalWheelRepair
import MettapediaFourColor.SingleClusterCarrier
import MettapediaFourColor.QuotientDartColoring

/-!
# The paired-terminal law on an actual planar quotient

Connectedness of the actual cluster and its exterior supplies the planar
carrier and faithful quotient labels. A complete smaller dart colouring
then supplies the shared triangular-terminal choice and reconstructs the
whole source. The operation is strict in actual retained darts.
-/
namespace FourColor.PairedTerminalWheelCarrierRepair

open SimpleGraph PairedTerminalWheel
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation ExceptionalOverlap

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] (rotation : SimpleGraphDartRotation.Data G) (tri : Triangular rotation)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (P : PairedTerminalWheel.Data G)
  (exterior : (G.induce P.clusterᶜ).Connected)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem crosses : ∃ v ∈ P.cluster, ∃ w ∉ P.cluster, G.Adj v w := by
  exact ⟨P.point (.inl ⟨2*P.pairs,by omega⟩),P.point_inside _,P.left,
    P.left_outside,P.left_attached⟩

include sphere exterior in
theorem planar_and_faithful :
    (QuotientDartGeometry.carrier rotation tri P.quotient).Planar ∧
      ∀ a b : {d : G.Dart // QuotientDartGeometry.keep P.quotient d},
        (QuotientDartGeometry.carrier rotation tri P.quotient).CNode a b ↔
          P.quotient a.val.fst = P.quotient b.val.fst :=
  SingleClusterCarrier.planar_and_faithful rotation tri sphere P.cluster
    P.connected exterior (crosses P)

include sphere exterior in
theorem reconstruct (k : {d : G.Dart // QuotientDartGeometry.keep P.quotient d} → Color)
    (proper : (QuotientDartGeometry.carrier rotation tri P.quotient).GraphColoring k) :
    ∃ C : P.source.Coloring Color, ∃ full : G.Coloring Color,
      (∀ d, C (P.quotient d.val.fst) = k d) ∧
      (∀ v, v ∉ P.active → full v = C (P.quotient v)) := by
  have faithful := (planar_and_faithful rotation tri sphere P exterior).2
  let C := QuotientDartColoring.coloring rotation tri P.quotient
    (SingleClusterCarrier.label_surjective rotation sphere P.cluster (crosses P))
    (fun a b same => (faithful a b).mpr same) k proper
  obtain ⟨full,unchanged⟩ := PairedTerminalWheel.reconstruct P C
  exact ⟨C,full,fun d => QuotientDartColoring.coloring_dart rotation tri P.quotient
    _ _ k proper d,unchanged⟩

include sphere exterior in
theorem smaller_admissible :
    Hypermap.PlanarBridgelessPlainPrecubic
      (QuotientDartGeometry.carrier rotation tri P.quotient).dual ∧
      Nat.card {d : G.Dart // QuotientDartGeometry.keep P.quotient d} < Nat.card G.Dart := by
  have planar := (planar_and_faithful rotation tri sphere P exterior).1
  exact ⟨⟨⟨⟨(Hypermap.planar_dual _).mpr planar,
    (Hypermap.bridgeless_dual _).mpr (QuotientDartGeometry.loopless _ _ _)⟩,
      (Hypermap.plain_dual _).mpr (QuotientDartGeometry.plain _ _ _)⟩,
      QuotientDartGeometry.dual_precubic _ _ _⟩,P.strict_darts⟩

end
end FourColor.PairedTerminalWheelCarrierRepair
