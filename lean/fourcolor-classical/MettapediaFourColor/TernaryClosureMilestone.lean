import MettapediaFourColor.TernaryBranchingConsumers
import MettapediaFourColor.BinaryCollarHistory
import MettapediaFourColor.OctahedralLoopComponents

/-!
# Supplied branching closure with continuing native reductions

One common complete field passes from an arbitrary nonleaf ternary disk
through both cap quotients and every subsequent two-row collar quotient.
The short terminal has a formula field in either length parity. The
constructive class is defined by geometry, not by successful histories.
-/

namespace FourColor.TernaryClosureMilestone

open SimpleGraph Color CappedAnnulus TernaryCapTree
set_option backward.isDefEq.respectTransparency false

noncomputable section

variable (l m r : TernaryCapTree.Tree) (mode : Bool) (n : ℕ)

abbrev terminal (n : ℕ) := CappedAnnulus.graph CoupledCapTemplates.collapsed
  CoupledCapTemplates.collapsed n

theorem compatible_native_caps :
    ((TernaryNativeHistory.cluster l m r mode).leftCarrier TwoChordCap.certified n).GraphColoring
      (TernaryNativeHistory.firstNativeField l m r mode n) ∧
    (TwoChordCap.clusterData.rightCarrier CoupledCapTemplates.collapsed n).GraphColoring
      (TernaryNativeHistory.secondNativeField mode n) ∧
    (∀ v, v ∉ leftActive (TernaryNativeHistory.active l m r mode) TwoChordCap.certified n →
      colouring (.node l m r) mode n v = TernaryNativeHistory.middleField mode n
        (leftProject (TernaryNativeHistory.projection l m r mode) TwoChordCap.certified n v)) ∧
    (∀ v, v ∉ rightActive TwoChordReflectedModes.active CoupledCapTemplates.collapsed n →
      TernaryNativeHistory.middleField mode n v =
        BinaryBoundaryAnnulus.terminalField (CapModeWitness.signal mode)
          (TwoChordReflectedModes.signal_binary mode) n
            (rightProject TwoChordCap.projection CoupledCapTemplates.collapsed n v)) :=
  ⟨TernaryNativeHistory.firstNativeField_proper l m r mode n,
    TernaryNativeHistory.secondNativeField_proper mode n,
    TernaryNativeHistory.first_reconstructs l m r mode n,
    TernaryNativeHistory.second_reconstructs mode n⟩

theorem compatible_native_collars :
    (AnnularCollar.longCarrier CoupledCapTemplates.collapsed n).GraphColoring
      (BinaryCollarHistory.longNativeField (CapModeWitness.signal mode)
        (TwoChordReflectedModes.signal_binary mode) n) ∧
    (∀ v : AnnularCollar.Long CoupledCapTemplates.collapsed n,
      AnnularCollar.fromLong CoupledCapTemplates.collapsed n v ∉
        rightActive AnnularCollar.active CoupledCapTemplates.collapsed n →
      BinaryBoundaryAnnulus.terminalField (CapModeWitness.signal mode)
          (TwoChordReflectedModes.signal_binary mode) (n+2) v =
        BinaryBoundaryAnnulus.terminalField (CapModeWitness.signal mode)
          (TwoChordReflectedModes.signal_binary mode) n
            (AnnularCollar.waveProject CoupledCapTemplates.collapsed n v)) ∧
    FourColor.Hypermap.PlanarBridgelessPlainPrecubic
      (AnnularCollar.longCarrier CoupledCapTemplates.collapsed n).dual ∧
    Nat.card (AnnularCollar.LongDart CoupledCapTemplates.collapsed n) <
      Nat.card (terminal (n+2)).Dart ∧
    Nat.card (terminal (n+2)).Dart = Nat.card (terminal n).Dart+192 := by
  have guards := AnnularCollar.renewed_guards CoupledCapTemplates.collapsed n
  exact ⟨BinaryCollarHistory.longNativeField_proper _ _ n,
    BinaryCollarHistory.long_commutes _ _ n,
    AnnularCollar.long_admissible _ n,AnnularCollar.long_strict_darts _ n,guards.2.2.2.2⟩

include mode in
theorem terminal_supplied : Nonempty ((terminal (n%2)).Coloring Color) ∧
    Fintype.card (CappedAnnulus.Vertex CoupledCapTemplates.collapsed
      CoupledCapTemplates.collapsed (n%2)) = 34+16*(n%2) :=
  ⟨⟨BinaryBoundaryAnnulus.terminalField (CapModeWitness.signal mode)
    (TwoChordReflectedModes.signal_binary mode) (n%2)⟩,
    TernaryBranchingConsumers.terminal_vertices (n%2)⟩

/-- Exact normalized simple-dart accounting; native carrier descent is proved separately. -/
theorem normalized_dart_balance : Nat.card (TernaryCapTree.graph (.node l m r) mode n).Dart =
    Nat.card (terminal (n%2)).Dart+6*((cap (.node l m r) mode).size+10)+192*(n/2) := by
  have before := CappedAnnulus.dart_balance (cap (.node l m r) mode) TwoChordCap.certified n
  have after := CappedAnnulus.dart_balance CoupledCapTemplates.collapsed
    CoupledCapTemplates.collapsed (n%2)
  rw [CappedAnnulus.vertex_count] at before after
  change Nat.card (TernaryCapTree.graph (.node l m r) mode n).Dart+12 =
    6*((cap (.node l m r) mode).size+28+16*(n+1)) at before
  change Nat.card (terminal (n%2)).Dart+12 = 6*(9+9+16*(n%2+1)) at after
  have division := Nat.mod_add_div n 2
  omega

theorem unbounded_native_sources (bound : ℕ) : ∃ tree : TernaryCapTree.Tree,
    bound < junctions tree ∧
    Nonempty ((TernaryCapTree.graph tree false 0).Coloring Color) ∧
    SphericalSixStarSupply.Sphere (TernaryCapTree.graph tree false 0)
      (CappedAnnulus.rotation (cap tree false) TwoChordCap.certified 0) :=
  ⟨chain (bound+1),by rw [chain_junctions]; omega,
    ⟨colouring _ _ _⟩,TernaryCapTree.sphere _ _ _⟩

end
end FourColor.TernaryClosureMilestone
