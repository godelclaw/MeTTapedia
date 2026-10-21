import MettapediaFourColor.ThetaWheelJointRepair
import MettapediaFourColor.SingleClusterCarrier
import MettapediaFourColor.QuotientDartColoring

/-!
# A coupled-rim reduction on the actual planar dart carrier

One complete colouring of the faithful smaller carrier descends to one
literal quotient colouring and reconstructs both rims together. The
smaller planar dual has strictly fewer actual darts. Geometry and witness
transport are independent of noncolourability and reference minimality.
-/

namespace FourColor.ThetaWheelCarrierRepair

open SimpleGraph ThetaWheelOccurrence
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] (R : SimpleGraphDartRotation.Data G) (tri : Triangular R)
  (sphere : SphericalSixStarSupply.Sphere G R) (P : ThetaWheelOccurrence.Data G)
  (exterior : (G.induce P.clusterᶜ).Connected)

theorem crosses : ∃ v ∈ P.cluster, ∃ w ∉ P.cluster, G.Adj v w :=
  ⟨P.petal (.inr (.inl 0)),P.active_inside _,P.upper_free 0,
    P.upper_free_outside 0,P.upper_free_adj 0⟩

include sphere exterior in
theorem planar_and_faithful :
    (QuotientDartGeometry.carrier R tri P.quotient).Planar ∧
      ∀ a b : {d : G.Dart // QuotientDartGeometry.keep P.quotient d},
        (QuotientDartGeometry.carrier R tri P.quotient).CNode a b ↔
          P.quotient a.val.fst = P.quotient b.val.fst :=
  SingleClusterCarrier.planar_and_faithful R tri sphere P.cluster
    P.cluster_connected exterior (crosses P)

include sphere exterior in
/-- The supplied dart field, every exterior observation and both
reconstructed paths refer to the same complete colouring witness. -/
theorem reconstruct
    (k : {d : G.Dart // QuotientDartGeometry.keep P.quotient d} → Color)
    (proper : (QuotientDartGeometry.carrier R tri P.quotient).GraphColoring k) :
    ∃ C : P.source.Coloring Color, ∃ full : G.Coloring Color,
      (∀ d, C (P.quotient d.val.fst) = k d) ∧
      (∀ v, v ∉ P.active → full v = C (P.quotient v)) := by
  have faithful := (planar_and_faithful R tri sphere P exterior).2
  let C := QuotientDartColoring.coloring R tri P.quotient
    (SingleClusterCarrier.label_surjective R sphere P.cluster (crosses P))
    (fun a b same => (faithful a b).mpr same) k proper
  obtain ⟨full,unchanged⟩ := ThetaWheelJointRepair.reconstruct P C
  exact ⟨C,full,fun d => QuotientDartColoring.coloring_dart R tri P.quotient
    _ _ k proper d,unchanged⟩

include sphere exterior in
/-- The operation supplies an admissible strictly smaller planar dual.
No closure of a restricted source degree class is asserted. -/
theorem smaller_admissible :
    Hypermap.PlanarBridgelessPlainPrecubic
      (QuotientDartGeometry.carrier R tri P.quotient).dual ∧
      Nat.card {d : G.Dart // QuotientDartGeometry.keep P.quotient d} < Nat.card G.Dart := by
  have planar := (planar_and_faithful R tri sphere P exterior).1
  exact ⟨⟨⟨⟨(Hypermap.planar_dual _).mpr planar,
    (Hypermap.bridgeless_dual _).mpr (QuotientDartGeometry.loopless _ _ _)⟩,
      (Hypermap.plain_dual _).mpr (QuotientDartGeometry.plain _ _ _)⟩,
        QuotientDartGeometry.dual_precubic _ _ _⟩,P.strict_darts⟩

end
end FourColor.ThetaWheelCarrierRepair
