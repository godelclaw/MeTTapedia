import MettapediaFourColor.TernarySelectedBoundary
import MettapediaFourColor.TernaryCapTree
import MettapediaFourColor.TwoChordJointHistory

/-!
# Actual planar reductions of a branching tree with one shared field

Every nonleaf tree disk contracts to the common nine-vertex cap. Its
selected whole field reconstructs the original disk while retaining the
ordered root observations. The opposite locked cap contracts next, using
that same signal. Both steps use original darts and strictly decrease them.
-/

namespace FourColor.TernaryNativeHistory

open SimpleGraph Color CappedAnnulus
open TernaryCapTree
set_option backward.isDefEq.respectTransparency false

noncomputable section

variable (l m r : Tree) (mode : Bool) (n : ℕ)
abbrev tree := TernaryCapTree.Tree.node l m r
abbrev A := TernaryCapTree.cap (tree l m r) mode
abbrev disks := TernaryJunctionBoundary.disks
  (TernaryCapTree.cap l true) (TernaryCapTree.cap m true) (TernaryCapTree.cap r false)
abbrev projection := TernaryCapContraction.projection (disks l m r) mode
abbrev cluster := TernaryCapContraction.cluster (disks l m r) mode
abbrev active := TernarySelectedBoundary.active
  (TernaryCapTree.cap l true) (TernaryCapTree.cap m true) (TernaryCapTree.cap r false) mode

def middleField : (CappedAnnulus.graph CoupledCapTemplates.collapsed
    TwoChordCap.certified n).Coloring Color :=
  BinaryBoundaryAnnulus.assemble (CapModeWitness.signal mode)
    (TwoChordReflectedModes.signal_binary mode) CoupledCapTemplates.collapsed
    TwoChordCap.certified
    (BinaryBoundaryAnnulus.leftField (CapModeWitness.signal mode)
      (TwoChordReflectedModes.signal_binary mode))
    (TernaryCapTree.rightField mode n) n
    (BinaryBoundaryAnnulus.left_profile (CapModeWitness.signal mode)
      (TwoChordReflectedModes.signal_binary mode)) (TernaryCapTree.right_profile mode n)

theorem first_reconstructs (v : CappedAnnulus.Vertex (A l m r mode) TwoChordCap.certified n)
    (outside : v ∉ leftActive (active l m r mode) TwoChordCap.certified n) :
    TernaryCapTree.colouring (tree l m r) mode n v =
      middleField mode n (leftProject (projection l m r mode) TwoChordCap.certified n v) := by
  rcases v with (v | v) | row
  · exact TernarySelectedBoundary.fixed _ _ _ mode
      (TernaryCapTree.witness l true) (TernaryCapTree.witness m true)
      (TernaryCapTree.witness r false) v outside
  · rfl
  · rfl

theorem right_cap_fixed (v : TwoChordCap.Cap)
    (outside : v ∉ TwoChordReflectedModes.active) :
    TernaryCapTree.rightField mode n v = BinaryBoundaryAnnulus.rightValue
      (CapModeWitness.signal mode) n (TwoChordCap.collapse true v) := by
  change TwoChordReflectedModes.capField (!mode) v+TwoChordJointFamily.shift
    (BinaryBoundaryAnnulus.phase n) = _
  rw [← TwoChordCap.indexEquiv.apply_symm_apply v] at outside ⊢
  generalize TwoChordCap.indexEquiv.symm v = p at *
  change TwoChordReflectedModes.capField (!mode) (TwoChordCap.ofIndex p)+_ = _
  rw [TwoChordReflectedModes.field_at]
  rcases p with i | (s | j)
  · exact (outside (TwoChordReflectedModes.core_active i)).elim
  · change c0+TwoChordJointFamily.shift _ = BinaryBoundaryAnnulus.rightValue _ n
      (TwoChordCap.collapse true (TwoChordCap.rigidVertex s))
    rw [TwoChordJointFamily.rigid_collapsed]
    exact TwoChordJointFamily.shifted_rigid _
  · change CapModeWitness.signal (!mode) j+TwoChordJointFamily.shift _ =
      BinaryBoundaryAnnulus.rightValue (CapModeWitness.signal mode) n
        (TwoChordCap.collapse true (TwoChordCap.freeVertex j))
    have observed : BinaryBoundaryAnnulus.rightValue (CapModeWitness.signal mode) n
        (TwoChordCap.collapse true (TwoChordCap.freeVertex j)) =
      BinaryBoundaryAnnulus.signal (!(BinaryBoundaryAnnulus.phase n))
        (CapModeWitness.signal mode (TwoChordCap.mirror j)) := by fin_cases j <;> rfl
    have reflected : CapModeWitness.signal (!mode) j =
        CapModeWitness.signal mode (TwoChordCap.mirror j) := by
      have twice : TwoChordCap.mirror (TwoChordCap.mirror j) = j :=
        (by decide +kernel : ∀ i : TwoChordCap.Free,
          TwoChordCap.mirror (TwoChordCap.mirror i) = i) j
      have same := TwoChordReflectedModes.reflected_signal mode (TwoChordCap.mirror j)
      rwa [twice] at same
    rw [reflected]
    exact (TwoChordJointFamily.shifted_signal _ _).trans observed.symm

theorem second_reconstructs
    (v : CappedAnnulus.Vertex CoupledCapTemplates.collapsed TwoChordCap.certified n)
    (outside : v ∉ rightActive TwoChordReflectedModes.active CoupledCapTemplates.collapsed n) :
    middleField mode n v = BinaryBoundaryAnnulus.terminalField (CapModeWitness.signal mode)
      (TwoChordReflectedModes.signal_binary mode) n
        (rightProject TwoChordCap.projection CoupledCapTemplates.collapsed n v) := by
  rcases v with (v | v) | row
  · rfl
  · exact right_cap_fixed mode n v outside
  · rfl

def firstNativeField : (cluster l m r mode).LeftDart TwoChordCap.certified n → Color :=
  fun d => middleField mode n
    (leftProject (projection l m r mode) TwoChordCap.certified n d.val.fst)
def secondNativeField : TwoChordCap.clusterData.RightDart CoupledCapTemplates.collapsed n → Color :=
  fun d => BinaryBoundaryAnnulus.terminalField (CapModeWitness.signal mode)
    (TwoChordReflectedModes.signal_binary mode) n
      (rightProject TwoChordCap.projection CoupledCapTemplates.collapsed n d.val.fst)

theorem firstNativeField_proper :
    ((cluster l m r mode).leftCarrier TwoChordCap.certified n).GraphColoring
      (firstNativeField l m r mode n) :=
  QuotientDartFieldLift.through_iso (CappedAnnulus.rotation (A l m r mode) TwoChordCap.certified n)
    (CappedAnnulus.triangular (A l m r mode) TwoChordCap.certified n)
    (SingleClusterQuotient.quotient ((cluster l m r mode).leftCluster TwoChordCap.certified n))
    ((cluster l m r mode).leftQuotientIso TwoChordCap.certified n)
    (leftProject (projection l m r mode) TwoChordCap.certified n)
    ((cluster l m r mode).left_quotient_observation TwoChordCap.certified n) (middleField mode n)

theorem secondNativeField_proper :
    (TwoChordCap.clusterData.rightCarrier CoupledCapTemplates.collapsed n).GraphColoring
      (secondNativeField mode n) :=
  QuotientDartFieldLift.through_iso
    (CappedAnnulus.rotation CoupledCapTemplates.collapsed TwoChordCap.certified n)
    (CappedAnnulus.triangular CoupledCapTemplates.collapsed TwoChordCap.certified n)
    (SingleClusterQuotient.quotient
      (TwoChordCap.clusterData.rightCluster CoupledCapTemplates.collapsed n))
    (TwoChordCap.clusterData.rightQuotientIso CoupledCapTemplates.collapsed n)
    (rightProject TwoChordCap.projection CoupledCapTemplates.collapsed n)
    (TwoChordCap.clusterData.right_quotient_observation CoupledCapTemplates.collapsed n)
    (BinaryBoundaryAnnulus.terminalField (CapModeWitness.signal mode)
      (TwoChordReflectedModes.signal_binary mode) n)

theorem first_strict : Nat.card ((cluster l m r mode).LeftDart TwoChordCap.certified n) <
    Nat.card (TernaryCapTree.graph (tree l m r) mode n).Dart := by
  obtain ⟨u,v,hu,hv,edge⟩ := TernaryCapContraction.contraction_edge (disks l m r) mode
  exact (cluster l m r mode).left_strict_darts TwoChordCap.certified n u v edge hu hv

theorem second_strict : Nat.card
    (TwoChordCap.clusterData.RightDart CoupledCapTemplates.collapsed n) <
      Nat.card (CappedAnnulus.graph CoupledCapTemplates.collapsed TwoChordCap.certified n).Dart :=
  TwoChordCap.clusterData.right_strict_darts CoupledCapTemplates.collapsed n 0 1
    (by decide +kernel) (by change (0 : ℕ) < 20; decide +kernel)
    (by change (1 : ℕ) < 20; decide +kernel)

theorem native_steps :
    FourColor.Hypermap.PlanarBridgelessPlainPrecubic
      ((cluster l m r mode).leftCarrier TwoChordCap.certified n).dual ∧
    FourColor.Hypermap.PlanarBridgelessPlainPrecubic
      (TwoChordCap.clusterData.rightCarrier CoupledCapTemplates.collapsed n).dual ∧
    Nat.card ((cluster l m r mode).LeftDart TwoChordCap.certified n) <
      Nat.card (TernaryCapTree.graph (tree l m r) mode n).Dart ∧
    Nat.card (TwoChordCap.clusterData.RightDart CoupledCapTemplates.collapsed n) <
      Nat.card (CappedAnnulus.graph CoupledCapTemplates.collapsed TwoChordCap.certified n).Dart :=
  ⟨(cluster l m r mode).left_admissible TwoChordCap.certified n,
    TwoChordCap.clusterData.right_admissible CoupledCapTemplates.collapsed n,
    first_strict l m r mode n,second_strict n⟩

theorem first_quotient : (TernaryCapTree.graph (tree l m r) mode n).map
    (leftProject (projection l m r mode) TwoChordCap.certified n) =
      CappedAnnulus.graph CoupledCapTemplates.collapsed TwoChordCap.certified n :=
  CappedAnnulus.left_map _ _ _

theorem joint_quotient : (TernaryCapTree.graph (tree l m r) mode n).map
    (jointProject (projection l m r mode) TwoChordCap.projection n) =
      CappedAnnulus.graph CoupledCapTemplates.collapsed CoupledCapTemplates.collapsed n :=
  CappedAnnulus.joint_map _ _ _

end
end FourColor.TernaryNativeHistory
