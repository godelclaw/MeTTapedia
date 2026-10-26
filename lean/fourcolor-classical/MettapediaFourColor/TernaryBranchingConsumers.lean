import MettapediaFourColor.TernaryNativeHistory

/-!
# Distinct branching consumers of the same native operation

The first source has one junction and three locked leaves. The second
has two junctions, four different leaf constructors and a longer collar.
Geometry, complete fields and both native guards are supplied, not assumed.
-/

namespace FourColor.TernaryBranchingConsumers

open SimpleGraph Color CappedAnnulus TernaryCapTree
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536

def wheelLeaf : TernaryCapTree.Tree := .leaf (.old .wheel)
def coupledLeaf : TernaryCapTree.Tree := .leaf (.old .coupled)
def exchangedLeaf : TernaryCapTree.Tree := .leaf (.old .exchanged)
def mixedInner : TernaryCapTree.Tree := .node wheelLeaf lockedLeaf exchangedLeaf
def mixedTree : TernaryCapTree.Tree := .node mixedInner coupledLeaf lockedLeaf

noncomputable section

theorem first_vertices :
    Fintype.card (CappedAnnulus.Vertex (cap (chain 1) false) TwoChordCap.certified 0) = 354 := by
  rw [chain_vertices]

theorem mixed_vertices :
    Fintype.card (CappedAnnulus.Vertex (cap mixedTree true) TwoChordCap.certified 2) = 665 := by
  rw [CappedAnnulus.vertex_count]
  have inner_size : (cap mixedInner true).size = 307 := by
    change (TernaryJunctionBoundary.cap (cap wheelLeaf true) (cap lockedLeaf true)
      (cap exchangedLeaf false) true).size = 307
    rw [TernaryJunctionBoundary.size]
    rfl
  change (TernaryJunctionBoundary.cap (cap mixedInner true) (cap coupledLeaf true)
    (cap lockedLeaf false) true).size+28+16*(2+1) = 665
  rw [TernaryJunctionBoundary.size,inner_size]
  change 226+307+28+28+28+16*(2+1) = 665
  omega

theorem mixed_junctions : junctions mixedTree = 2 := rfl

theorem first_supplied :
    SphericalSixStarSupply.Sphere (graph (chain 1) false 0)
      (CappedAnnulus.rotation (cap (chain 1) false) TwoChordCap.certified 0) ∧
    Nonempty ((graph (chain 1) false 0).Coloring Color) ∧
    FourColor.Hypermap.PlanarBridgelessPlainPrecubic
      ((TernaryNativeHistory.cluster lockedLeaf lockedLeaf lockedLeaf false).leftCarrier
        TwoChordCap.certified 0).dual ∧
    Nat.card ((TernaryNativeHistory.cluster lockedLeaf lockedLeaf lockedLeaf false).LeftDart
      TwoChordCap.certified 0) < Nat.card (graph (chain 1) false 0).Dart :=
  ⟨TernaryCapTree.sphere _ _ _,⟨colouring _ _ _⟩,
    (TernaryNativeHistory.native_steps lockedLeaf lockedLeaf lockedLeaf false 0).1,
    TernaryNativeHistory.first_strict lockedLeaf lockedLeaf lockedLeaf false 0⟩

theorem mixed_supplied :
    SphericalSixStarSupply.Sphere (graph mixedTree true 2)
      (CappedAnnulus.rotation (cap mixedTree true) TwoChordCap.certified 2) ∧
    Nonempty ((graph mixedTree true 2).Coloring Color) ∧
    FourColor.Hypermap.PlanarBridgelessPlainPrecubic
      ((TernaryNativeHistory.cluster mixedInner coupledLeaf lockedLeaf true).leftCarrier
        TwoChordCap.certified 2).dual ∧
    Nat.card ((TernaryNativeHistory.cluster mixedInner coupledLeaf lockedLeaf true).LeftDart
      TwoChordCap.certified 2) < Nat.card (graph mixedTree true 2).Dart :=
  ⟨TernaryCapTree.sphere _ _ _,⟨colouring _ _ _⟩,
    (TernaryNativeHistory.native_steps mixedInner coupledLeaf lockedLeaf true 2).1,
    TernaryNativeHistory.first_strict mixedInner coupledLeaf lockedLeaf true 2⟩

theorem middle_vertices (n : ℕ) : Fintype.card
    (CappedAnnulus.Vertex CoupledCapTemplates.collapsed TwoChordCap.certified n) = 53+16*n := by
  rw [CappedAnnulus.vertex_count]
  change 9+28+16*(n+1) = 53+16*n
  omega

theorem terminal_vertices (n : ℕ) : Fintype.card
    (CappedAnnulus.Vertex CoupledCapTemplates.collapsed CoupledCapTemplates.collapsed n) =
      34+16*n := by
  rw [CappedAnnulus.vertex_count]
  change 9+9+16*(n+1) = 34+16*n
  omega

/-- Supply of a continued step follows from the first quotient geometry. -/
theorem continued_step_supplied (n : ℕ) :
    SphericalSixStarSupply.Sphere
      (CappedAnnulus.graph CoupledCapTemplates.collapsed TwoChordCap.certified n)
      (CappedAnnulus.rotation CoupledCapTemplates.collapsed TwoChordCap.certified n) ∧
    FourColor.Hypermap.PlanarBridgelessPlainPrecubic
      (TwoChordCap.clusterData.rightCarrier CoupledCapTemplates.collapsed n).dual ∧
    Nat.card (TwoChordCap.clusterData.RightDart CoupledCapTemplates.collapsed n) <
      Nat.card (CappedAnnulus.graph CoupledCapTemplates.collapsed TwoChordCap.certified n).Dart :=
  ⟨CappedAnnulus.sphere _ _ _,
    TwoChordCap.clusterData.right_admissible CoupledCapTemplates.collapsed n,
    TernaryNativeHistory.second_strict n⟩

end
end FourColor.TernaryBranchingConsumers
