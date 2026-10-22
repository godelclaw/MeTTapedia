import MettapediaFourColor.TwoChordCap
import MettapediaFourColor.MixedCapNative

/-!
# The literal planar quotient behind the boundary obstruction

The usual twenty-vertex fibre remains connected after the second exchange.
Its quotient is exactly the collapsed cap, with all ordered attachments.
Thus failure of prescribed-witness reconstruction occurs on an actual
planar smaller map, not an invented boundary relation.
-/

namespace FourColor.TwoChordCap

open SimpleGraph CappedAnnulus Mettapedia.GraphTheory.FourColor
set_option backward.isDefEq.respectTransparency false

def cluster : Set Cap := {v | v.val < 20}
instance : DecidablePred (· ∈ cluster) := fun _ => inferInstanceAs (Decidable (_ < 20))
def collapse (side : Bool) (v : Cap) : Fin 9 := ThetaCappedBand.collapseCap side v

set_option maxHeartbeats 1000000 in
-- Complete edge and attachment lifts for this fixed geometric cap.
def projection : CapMap certified CoupledCapTemplates.collapsed where
  value := collapse
  surjective := by decide +kernel
  edge_sound := by decide +kernel
  attach_sound := by decide +kernel
  edge_complete := by decide +kernel
  attach_complete := by decide +kernel

theorem fibres : ∀ side : Bool, ∀ u v : Cap,
    collapse side u = collapse side v ↔ u = v ∨ u ∈ cluster ∧ v ∈ cluster := by
  decide +kernel

theorem tree : ∀ v : Cap, v ∈ cluster →
    ThetaCappedBand.capTreeParent true v ∈ cluster ∧ (v ≠ 12 →
      graph.Adj v (ThetaCappedBand.capTreeParent true v) ∧
        ThetaCappedBand.capTreeRank true (ThetaCappedBand.capTreeParent true v) <
          ThetaCappedBand.capTreeRank true v) := by
  change ∀ v : Cap, v.val < 20 →
    (ThetaCappedBand.capTreeParent true v).val < 20 ∧ (v ≠ 12 →
      graph.Adj v (ThetaCappedBand.capTreeParent true v) ∧
        ThetaCappedBand.capTreeRank true (ThetaCappedBand.capTreeParent true v) <
          ThetaCappedBand.capTreeRank true v)
  decide +kernel

theorem cluster_connected : (graph.induce cluster).Connected := by
  let root : cluster := ⟨12,by decide +kernel⟩
  let parent (v : cluster) : cluster :=
    ⟨ThetaCappedBand.capTreeParent true v.val,(tree v.val v.property).1⟩
  apply RankedGraphConnectivity.connected _ root parent
    (fun v => ThetaCappedBand.capTreeRank true v.val)
  intro v different
  exact (tree v.val v.property).2 (fun same => different (Subtype.ext same))

def outsideColumn (side : Bool) (v : Cap) : Column :=
  if side then ThetaCappedBand.rightFreeColumn v else ThetaCappedBand.leftFreeColumn v
theorem outside_attached : ∀ side : Bool, ∀ v : Cap, v ∉ cluster →
    certified.attach side v (outsideColumn side v) := by decide +kernel

def clusterData : CapCluster projection where
  cluster := cluster
  connected := cluster_connected
  gate_inside := by change (12 : Cap) ∈ cluster; decide +kernel
  fibres := fibres
  outsideColumn := outsideColumn
  outsideAttached := outside_attached

noncomputable section

theorem native_geometry (right : CapData) (n : ℕ) :
    Hypermap.PlanarBridgelessPlainPrecubic (clusterData.leftCarrier right n).dual ∧
      Nat.card (clusterData.LeftDart right n) <
        Nat.card (CappedAnnulus.graph certified right n).Dart :=
  ⟨clusterData.left_admissible right n,
    clusterData.left_strict_darts right n 0 1 (by decide +kernel)
      (by change (0 : Cap) ∈ cluster; decide +kernel)
      (by change (1 : Cap) ∈ cluster; decide +kernel)⟩

theorem actual_quotient (right : CapData) (n : ℕ) :
    (CappedAnnulus.graph certified right n).map (leftProject projection right n) =
      CappedAnnulus.graph CoupledCapTemplates.collapsed right n :=
  CappedAnnulus.left_map projection right n

end
end FourColor.TwoChordCap
