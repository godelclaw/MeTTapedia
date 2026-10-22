import MettapediaFourColor.MixedCapInduction
import MettapediaFourColor.CappedAnnulusNativeRepair

/-!
# Supplied native reductions in the mixed cap class

Every nonterminal cap independently supplies its connected contraction
fibre and connected exterior. Its smaller carrier is planar, bridgeless,
plain and precubic, with strict actual dart descent. The normalized next
graph remains in the same geometric class, for every annular length.
-/

namespace FourColor.MixedCapFamily

open SimpleGraph CappedAnnulus
open Mettapedia.GraphTheory.FourColor
set_option backward.isDefEq.respectTransparency false

noncomputable section

def clusterData (k : Kind) : CapCluster (projection k) where
  cluster := cluster k
  connected := cluster_connected k
  gate_inside := by cases k <;> decide +kernel
  fibres := collapse_fibres k
  outsideColumn := outsideColumn k
  outsideAttached := outside_attached k

theorem native_left (left right : Kind) (n : ℕ) (nonterminal : left ≠ .collapsed) :
    FourColor.Hypermap.PlanarBridgelessPlainPrecubic
      ((clusterData left).leftCarrier (cap right) n).dual ∧
    Nat.card ((clusterData left).LeftDart (cap right) n) < Nat.card (graph left right n).Dart := by
  have edge := internal_edge left nonterminal
  exact ⟨(clusterData left).left_admissible (cap right) n,
    (clusterData left).left_strict_darts (cap right) n 0 1 edge.1 edge.2.1 edge.2.2⟩

theorem native_right (left right : Kind) (n : ℕ) (nonterminal : right ≠ .collapsed) :
    FourColor.Hypermap.PlanarBridgelessPlainPrecubic
      ((clusterData right).rightCarrier (cap left) n).dual ∧
    Nat.card ((clusterData right).RightDart (cap left) n) < Nat.card (graph left right n).Dart := by
  have edge := internal_edge right nonterminal
  exact ⟨(clusterData right).right_admissible (cap left) n,
    (clusterData right).right_strict_darts (cap left) n 0 1 edge.1 edge.2.1 edge.2.2⟩

theorem native_left_reconstruction (left right : Kind) (n : ℕ)
    (k : (clusterData left).LeftDart (cap right) n → Color)
    (proper : ((clusterData left).leftCarrier (cap right) n).GraphColoring k) :
    ∃ field : (graph .collapsed right n).Coloring Color,
    ∃ full : (graph left right n).Coloring Color,
      (∀ d, field (CappedAnnulus.leftProject (projection left) (cap right) n d.val.fst) = k d) ∧
      (∀ v, v ∉ CappedAnnulus.leftActive (active left) (cap right) n →
        full v = field (CappedAnnulus.leftProject (projection left) (cap right) n v)) :=
  (clusterData left).left_reconstruct (active left) (unattached left false) (repairs left)
    (cap right) n k proper

theorem native_right_reconstruction (left right : Kind) (n : ℕ)
    (k : (clusterData right).RightDart (cap left) n → Color)
    (proper : ((clusterData right).rightCarrier (cap left) n).GraphColoring k) :
    ∃ field : (graph left .collapsed n).Coloring Color,
    ∃ full : (graph left right n).Coloring Color,
      (∀ d, field (CappedAnnulus.rightProject (projection right) (cap left) n d.val.fst) = k d) ∧
      (∀ v, v ∉ CappedAnnulus.rightActive (active right) (cap left) n →
        full v = field (CappedAnnulus.rightProject (projection right) (cap left) n v)) :=
  (clusterData right).right_reconstruct (active right) (unattached right true) (repairs right)
    (cap left) n k proper

/-- The next native move is supplied after the first, rather than
being a second unrelated application on the original graph. -/
theorem two_native_steps (left right : Kind) (n : ℕ)
    (left_full : left ≠ .collapsed) (right_full : right ≠ .collapsed) :
    FourColor.Hypermap.PlanarBridgelessPlainPrecubic
      ((clusterData left).leftCarrier (cap right) n).dual ∧
    FourColor.Hypermap.PlanarBridgelessPlainPrecubic
      ((clusterData right).rightCarrier (cap .collapsed) n).dual ∧
    Nat.card ((clusterData left).LeftDart (cap right) n) < Nat.card (graph left right n).Dart ∧
    Nat.card ((clusterData right).RightDart (cap .collapsed) n) <
      Nat.card (graph .collapsed right n).Dart ∧
    Nat.card (graph left right n).Dart = Nat.card (graph .collapsed .collapsed n).Dart +
      dartLoss left + dartLoss right := by
  have first := native_left left right n left_full
  have second := native_right .collapsed right n right_full
  exact ⟨first.1,second.1,first.2,second.2,by
    rw [left_dart_decrease,right_dart_decrease]
    omega⟩

/-- One complete constructive witness, the exact simultaneous quotient,
both actual smaller carriers and their renewed spherical graphs. -/
theorem supplied_constructive_chain (left right : Kind) (n : ℕ)
    (left_full : left ≠ .collapsed) (right_full : right ≠ .collapsed) :
    ∃ full : (graph left right n).Coloring Color,
      (∀ row : Row n × Column, full (.inr row) = baseColouring n (.inr row)) ∧
      SphericalSixStarSupply.Sphere (graph left right n) (rotation left right n) ∧
      SphericalSixStarSupply.Sphere (graph .collapsed right n) (rotation .collapsed right n) ∧
      SphericalSixStarSupply.Sphere (graph .collapsed .collapsed n) (rotation .collapsed .collapsed n) ∧
      (graph left right n).map (CappedAnnulus.jointProject (projection left) (projection right) n) =
        graph .collapsed .collapsed n ∧
      FourColor.Hypermap.PlanarBridgelessPlainPrecubic
        ((clusterData left).leftCarrier (cap right) n).dual ∧
      FourColor.Hypermap.PlanarBridgelessPlainPrecubic
        ((clusterData right).rightCarrier (cap .collapsed) n).dual ∧
      Nat.card ((clusterData left).LeftDart (cap right) n) < Nat.card (graph left right n).Dart ∧
      Nat.card ((clusterData right).RightDart (cap .collapsed) n) <
        Nat.card (graph .collapsed right n).Dart ∧
      Nat.card (graph left right n).Dart = Nat.card (graph .collapsed .collapsed n).Dart +
        dartLoss left + dartLoss right := by
  obtain ⟨full,rows⟩ := whole_field left right n
  have native := two_native_steps left right n left_full right_full
  exact ⟨full,rows,CappedAnnulus.sphere _ _ _,CappedAnnulus.sphere _ _ _,
    CappedAnnulus.sphere _ _ _,CappedAnnulus.joint_map _ _ _,native⟩

end
end FourColor.MixedCapFamily
