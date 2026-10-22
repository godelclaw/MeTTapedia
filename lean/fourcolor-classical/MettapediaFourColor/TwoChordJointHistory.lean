import MettapediaFourColor.TwoChordJointFamily
import MettapediaFourColor.BinaryCollarHistory
import MettapediaFourColor.QuotientDartFieldLift

/-!
# Complete joint witnesses through both cap quotients and every collar

The constructed terminal field determines both cap fields. Their actual
nonactive observations agree with the literal projections. A different
proper terminal field is proved unable to extend. The successful field
is constructed from the small core, rather than assumed to exist.
-/

namespace FourColor.TwoChordJointFamily

open SimpleGraph Color CappedAnnulus BinaryBoundaryAnnulus
set_option backward.isDefEq.respectTransparency false

noncomputable section

def active : Set (CappedAnnulus.Cap A) := {v | v.val < 12 ∧ v.val ≠ 2 ∧ v.val ≠ 3}
instance : DecidablePred (· ∈ active) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
theorem core_active : ∀ i : TwoChordCap.Core, TwoChordCap.coreVertex i ∈ active := by
  change ∀ i : TwoChordCap.Core, (TwoChordCap.coreVertex i).val < 12 ∧
    (TwoChordCap.coreVertex i).val ≠ 2 ∧ (TwoChordCap.coreVertex i).val ≠ 3
  decide +kernel
theorem rigid_collapsed : ∀ side : Bool, ∀ r : TwoChordCap.Rigid,
    TwoChordCap.collapse side (TwoChordCap.rigidVertex r) = 0 := by decide +kernel

theorem left_cap_fixed (v : CappedAnnulus.Cap A) (outside : v ∉ active) :
    TwoChordCap.capField v = leftValue b (TwoChordCap.collapse false v) := by
  rw [← TwoChordCap.indexEquiv.apply_symm_apply v] at outside ⊢
  generalize TwoChordCap.indexEquiv.symm v = p at *
  change TwoChordCap.capField (TwoChordCap.ofIndex p) = _
  rw [TwoChordCap.capField_at]
  rcases p with i | (r | j)
  · exact (outside (core_active i)).elim
  · change c0 = leftValue b (TwoChordCap.collapse false (TwoChordCap.rigidVertex r))
    rw [rigid_collapsed]
    rfl
  · change TwoChordCap.freeValue j =
      leftValue b (TwoChordCap.collapse false (TwoChordCap.freeVertex j))
    fin_cases j <;> rfl

theorem right_cap_fixed (n : ℕ) (v : CappedAnnulus.Cap A) (outside : v ∉ active) :
    rightField n v = rightValue b n (TwoChordCap.collapse true v) := by
  change TwoChordCap.capField v+shift (phase n) = _
  rw [← TwoChordCap.indexEquiv.apply_symm_apply v] at outside ⊢
  generalize TwoChordCap.indexEquiv.symm v = p at *
  change TwoChordCap.capField (TwoChordCap.ofIndex p)+shift (phase n) = _
  rw [TwoChordCap.capField_at]
  rcases p with i | (r | j)
  · exact (outside (core_active i)).elim
  · change c0+shift (phase n) =
      rightValue b n (TwoChordCap.collapse true (TwoChordCap.rigidVertex r))
    rw [rigid_collapsed]
    exact shifted_rigid _
  · change TwoChordCap.freeValue j+shift (phase n) =
      rightValue b n (TwoChordCap.collapse true (TwoChordCap.freeVertex j))
    have observed : rightValue b n (TwoChordCap.collapse true (TwoChordCap.freeVertex j)) =
        signal (!(phase n)) (b (TwoChordCap.mirror j)) := by fin_cases j <;> rfl
    rw [observed]
    have palindrome : b (TwoChordCap.mirror j) = b j := TwoChordCap.free_palindrome j
    rw [palindrome]
    exact shifted_signal _ _

def middleField (n : ℕ) : (CappedAnnulus.graph CoupledCapTemplates.collapsed A n).Coloring Color :=
  BinaryBoundaryAnnulus.assemble b binary CoupledCapTemplates.collapsed A
    (BinaryBoundaryAnnulus.leftField b binary) (rightField n) n
    (BinaryBoundaryAnnulus.left_profile b binary) (right_profile n)

theorem first_reconstructs (n : ℕ) (v : Vertex n) (outside : v ∉ leftActive active A n) :
    colouring n v = middleField n (leftProject TwoChordCap.projection A n v) := by
  rcases v with (v | v) | row
  · exact left_cap_fixed v outside
  · rfl
  · rfl

theorem second_reconstructs (n : ℕ)
    (v : CappedAnnulus.Vertex CoupledCapTemplates.collapsed A n)
    (outside : v ∉ rightActive active CoupledCapTemplates.collapsed n) :
    middleField n v = terminalField b binary n
      (rightProject TwoChordCap.projection CoupledCapTemplates.collapsed n v) := by
  rcases v with (v | v) | row
  · rfl
  · exact right_cap_fixed n v outside
  · rfl

theorem joint_reconstructs (n : ℕ) (v : Vertex n)
    (outside_left : v ∉ leftActive active A n) (outside_right : v ∉ rightActive active A n) :
    colouring n v = terminalField b binary n
      (jointProject TwoChordCap.projection TwoChordCap.projection n v) := by
  rcases v with (v | v) | row
  · exact left_cap_fixed v outside_left
  · exact right_cap_fixed n v outside_right
  · rfl

theorem wrong_terminal_witness (n : ℕ) :
    ∃ field : (CappedAnnulus.graph CoupledCapTemplates.collapsed
      CoupledCapTemplates.collapsed n).Coloring Color,
      ¬∃ full : (graph n).Coloring Color, ∀ c : Column,
        full (.inr (0,c)) = field (.inr (0,c)) := by
  refine ⟨MixedCapFamily.baseColouring n,?_⟩
  rintro ⟨full,fixed⟩
  exact TwoChordCap.no_two_colour_row A n full
    (fun c => by
      change TwoChordCap.Low (full (.inr (0,c)))
      rw [fixed]
      exact TwoChordCap.base_first_row_low n c)

def firstNativeField (n : ℕ) : TwoChordCap.clusterData.LeftDart A n → Color :=
  fun d => middleField n (leftProject TwoChordCap.projection A n d.val.fst)
def secondNativeField (n : ℕ) :
    TwoChordCap.clusterData.RightDart CoupledCapTemplates.collapsed n → Color :=
  fun d => terminalField b binary n
    (rightProject TwoChordCap.projection CoupledCapTemplates.collapsed n d.val.fst)

theorem firstNativeField_proper (n : ℕ) :
    (TwoChordCap.clusterData.leftCarrier A n).GraphColoring (firstNativeField n) :=
  QuotientDartFieldLift.through_iso (CappedAnnulus.rotation A A n)
    (CappedAnnulus.triangular A A n)
    (SingleClusterQuotient.quotient (TwoChordCap.clusterData.leftCluster A n))
    (TwoChordCap.clusterData.leftQuotientIso A n) (leftProject TwoChordCap.projection A n)
    (TwoChordCap.clusterData.left_quotient_observation A n) (middleField n)

theorem secondNativeField_proper (n : ℕ) :
    (TwoChordCap.clusterData.rightCarrier CoupledCapTemplates.collapsed n).GraphColoring
      (secondNativeField n) :=
  QuotientDartFieldLift.through_iso (CappedAnnulus.rotation CoupledCapTemplates.collapsed A n)
    (CappedAnnulus.triangular CoupledCapTemplates.collapsed A n)
    (SingleClusterQuotient.quotient
      (TwoChordCap.clusterData.rightCluster CoupledCapTemplates.collapsed n))
    (TwoChordCap.clusterData.rightQuotientIso CoupledCapTemplates.collapsed n)
    (rightProject TwoChordCap.projection CoupledCapTemplates.collapsed n)
    (TwoChordCap.clusterData.right_quotient_observation CoupledCapTemplates.collapsed n)
    (terminalField b binary n)

theorem every_length_supplied (n : ℕ) :
    Nonempty ((graph n).Coloring Color) ∧
    SphericalSixStarSupply.Sphere (graph n) (CappedAnnulus.rotation A A n) ∧
    (graph n).map (jointProject TwoChordCap.projection TwoChordCap.projection n) =
      CappedAnnulus.graph CoupledCapTemplates.collapsed CoupledCapTemplates.collapsed n ∧
    FourColor.Hypermap.PlanarBridgelessPlainPrecubic
      (TwoChordCap.clusterData.leftCarrier A n).dual ∧
    FourColor.Hypermap.PlanarBridgelessPlainPrecubic
      (TwoChordCap.clusterData.rightCarrier CoupledCapTemplates.collapsed n).dual ∧
    Nat.card (TwoChordCap.clusterData.LeftDart A n) < Nat.card (graph n).Dart ∧
    Nat.card (TwoChordCap.clusterData.RightDart CoupledCapTemplates.collapsed n) <
      Nat.card (CappedAnnulus.graph CoupledCapTemplates.collapsed A n).Dart :=
  ⟨⟨colouring n⟩,sphere n,joint_quotient n,native_steps n⟩

end
end FourColor.TwoChordJointFamily
