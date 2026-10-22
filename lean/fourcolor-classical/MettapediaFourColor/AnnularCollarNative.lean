import MettapediaFourColor.AnnularCollarRepair
import MettapediaFourColor.CappedAnnulusNativeRepair

/-!
# Native collar normalization, with an arbitrary cap at the other end

The connected fibre and its actual connected exterior supply a faithful
planar carrier. Every complete smaller witness reconstructs the collar.
Its simple quotient removes 32 vertices and 192 darts; strict descent of
the retained original darts is established independently.
-/

namespace FourColor.AnnularCollar

open SimpleGraph CappedAnnulus Mettapedia.GraphTheory.FourColor
set_option backward.isDefEq.respectTransparency false

def clusterParent (v : Cap) : Cap :=
  if v = 0 then 0 else if v.val < 25 then 0
  else ⟨v.val-16,by have := v.isLt; omega⟩
def clusterRank (v : Cap) : ℕ := if v = 0 then 0 else if v.val < 25 then 1 else 2

theorem cluster_tree : ∀ v : Cap, v ∈ cluster → clusterParent v ∈ cluster ∧
    (v ≠ 0 → graph.Adj v (clusterParent v) ∧ clusterRank (clusterParent v) < clusterRank v) := by
  decide +kernel

theorem connected_cluster : (graph.induce cluster).Connected := by
  let root : cluster := ⟨0,by decide +kernel⟩
  let parent (v : cluster) : cluster := ⟨clusterParent v.val,(cluster_tree v.val v.property).1⟩
  apply RankedGraphConnectivity.connected _ root parent (fun v => clusterRank v.val)
  intro v different
  exact (cluster_tree v.val v.property).2 (fun same => different (Subtype.ext same))

def outsideColumn (side : Bool) (v : Cap) : Column :=
  let c : Column := ⟨(v.val-25)%16,Nat.mod_lt _ (by decide)⟩
  if side then c else reflect c

theorem outside_attached : ∀ side : Bool, ∀ v : Cap, v ∉ cluster →
    attach side v (outsideColumn side v) := by
  decide +kernel

def clusterData : CapCluster projection where
  cluster := cluster
  connected := connected_cluster
  gate_inside := by change (40 : Cap) ∈ cluster; decide +kernel
  fibres := collapse_fibres
  outsideColumn := outsideColumn
  outsideAttached := outside_attached

noncomputable section

abbrev source (A : CapData) (n : ℕ) := CappedAnnulus.graph A certified n
abbrev target (A : CapData) (n : ℕ) := CappedAnnulus.graph A CoupledCapTemplates.collapsed n

theorem normalization (A : CapData) (n : ℕ) (field : (target A n).Coloring Color) :
    ∃ full : (source A n).Coloring Color,
      ∀ v, v ∉ rightActive active A n → full v = field (rightProject projection A n v) :=
  CappedAnnulus.reconstruct_right projection active (unattached true) repairs A n field

theorem native_geometry (A : CapData) (n : ℕ) :
    Hypermap.PlanarBridgelessPlainPrecubic (clusterData.rightCarrier A n).dual ∧
      Nat.card (clusterData.RightDart A n) < Nat.card (source A n).Dart :=
  ⟨clusterData.right_admissible A n,
    clusterData.right_strict_darts A n 0 (tip 0) (by decide +kernel)
      (by change (0 : Cap) ∈ cluster; decide +kernel)
      (by change tip 0 ∈ cluster; decide +kernel)⟩

theorem native_reconstruction (A : CapData) (n : ℕ)
    (k : clusterData.RightDart A n → Color)
    (proper : (clusterData.rightCarrier A n).GraphColoring k) :
    ∃ field : (target A n).Coloring Color,
    ∃ full : (source A n).Coloring Color,
      (∀ d, field (rightProject projection A n d.val.fst) = k d) ∧
      (∀ v, v ∉ rightActive active A n → full v = field (rightProject projection A n v)) :=
  clusterData.right_reconstruct active (unattached true) repairs A n k proper

theorem vertex_decrease (A : CapData) (n : ℕ) :
    Fintype.card (CappedAnnulus.Vertex A certified n) =
      Fintype.card (CappedAnnulus.Vertex A CoupledCapTemplates.collapsed n) + 32 := by
  rw [CappedAnnulus.vertex_count,CappedAnnulus.vertex_count]
  change A.size + 41 + 16*(n+1) = A.size + 9 + 16*(n+1) + 32
  omega

theorem dart_decrease (A : CapData) (n : ℕ) :
    Nat.card (source A n).Dart = Nat.card (target A n).Dart + 192 := by
  have before := CappedAnnulus.dart_balance A certified n
  have after := CappedAnnulus.dart_balance A CoupledCapTemplates.collapsed n
  have vertices := vertex_decrease A n
  change Nat.card (source A n).Dart + 12 =
    6*Fintype.card (CappedAnnulus.Vertex A certified n) at before
  change Nat.card (target A n).Dart + 12 =
    6*Fintype.card (CappedAnnulus.Vertex A CoupledCapTemplates.collapsed n) at after
  omega

end
end FourColor.AnnularCollar
