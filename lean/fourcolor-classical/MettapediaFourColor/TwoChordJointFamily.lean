import MettapediaFourColor.TwoChordCapField
import MettapediaFourColor.TwoChordCapProjection
import MettapediaFourColor.BinaryBoundaryAnnulus

/-!
# Two boundary-locked caps with one explicitly compatible joint field

The seven-vertex core quotient chooses mirrored free ports together.
Their palindrome survives the reversal at the other annular end. A
single colour permutation supplies that end's complete cap field.
Both ends then compose through the same binary signal at every length.
Neither cap is asserted to repair every smaller colouring.
-/

namespace FourColor.TwoChordJointFamily

open SimpleGraph Color CappedAnnulus BinaryBoundaryAnnulus
set_option backward.isDefEq.respectTransparency false

noncomputable section

abbrev A := TwoChordCap.certified
abbrev Vertex (n : ℕ) := CappedAnnulus.Vertex A A n
abbrev graph (n : ℕ) := CappedAnnulus.graph A A n
abbrev b := TwoChordCap.freeValue
theorem binary : ∀ j, Binary (b j) := TwoChordCap.free_binary

def reflect (c : Column) : Column := ⟨15-c.val,by omega⟩
theorem reflected_attachment : ∀ v : CappedAnnulus.Cap A, ∀ c : Column,
    A.attach true v c → A.attach false v (reflect c) := by decide +kernel
theorem reflected_index : ∀ c : Column,
    freeIndex (reflect c) = TwoChordCap.mirror (freeIndex c) := by
  decide +kernel
theorem signal_palindrome (c : Column) : b (freeIndex (reflect c)) = b (freeIndex c) := by
  rw [reflected_index]
  exact TwoChordCap.free_palindrome _

def shift (p : Bool) : Color := if p then c1 else c0
private theorem addition_injective : ∀ s : Color, Function.Injective (fun c : Color => c+s) := by
  decide +kernel
theorem shifted_rigid : ∀ p : Bool, c0+shift p = constant (!p) := by decide +kernel
theorem shifted_signal : ∀ p : Bool, ∀ c : Color, c+shift p = signal (!p) c := by decide +kernel

def rightField (n : ℕ) : A.graph.Coloring Color :=
  .mk (fun v => TwoChordCap.capField v+shift (phase n))
    (fun edge same => TwoChordCap.capField.valid edge (addition_injective _ same))

theorem right_profile (n : ℕ) (v : CappedAnnulus.Cap A) (c : Column)
    (attached : A.attach true v c) :
    rightField n v = constant (!(phase n)) ∨
      rightField n v = signal (!(phase n)) (b (freeIndex c)) := by
  have left : TwoChordCap.capField v = c0 ∨
      TwoChordCap.capField v = b (freeIndex (reflect c)) :=
    TwoChordCap.boundary_profile v (reflect c) (reflected_attachment v c attached)
  change TwoChordCap.capField v+shift (phase n) = constant (!(phase n)) ∨
    TwoChordCap.capField v+shift (phase n) = signal (!(phase n)) (b (freeIndex c))
  rcases left with same | same
  · rw [same,shifted_rigid]
    exact Or.inl rfl
  · rw [same,signal_palindrome,shifted_signal]
    exact Or.inr rfl

/-- Both cap witnesses are constructed, and their actual reversed
observations are proved compatible. There is no successful-choice input. -/
def colouring (n : ℕ) : (graph n).Coloring Color :=
  BinaryBoundaryAnnulus.assemble b binary A A TwoChordCap.capField (rightField n) n
    TwoChordCap.boundary_profile (right_profile n)

theorem left_observation (n : ℕ) (v : CappedAnnulus.Cap A) :
    colouring n (.inl (.inl v)) = TwoChordCap.capField v := rfl
theorem right_observation (n : ℕ) (v : CappedAnnulus.Cap A) :
    colouring n (.inl (.inr v)) = rightField n v := rfl
theorem row_observation (n : ℕ) (i : Row n) (c : Column) :
    colouring n (.inr (i,c)) = rowValue b i.val c := rfl

theorem sphere (n : ℕ) : SphericalSixStarSupply.Sphere (graph n) (CappedAnnulus.rotation A A n) :=
  CappedAnnulus.sphere _ _ _
theorem vertex_count (n : ℕ) : Fintype.card (Vertex n) = 72+16*n := by
  rw [CappedAnnulus.vertex_count]
  change 28+28+16*(n+1) = 72+16*n
  omega
theorem unbounded (bound : ℕ) : ∃ n, bound < Fintype.card (Vertex n) :=
  CappedAnnulus.unbounded A A bound

theorem degree_domain (n : ℕ) (v : Vertex n) :
    (graph n).degree v = 5 ∨ (graph n).degree v = 6 ∨ (graph n).degree v = 7 := by
  rw [(CappedAnnulus.rows A A n).degree]
  rcases v with (v | v) | ⟨i,c⟩
  · simp only [CappedAnnulus.rows,CappedAnnulus.star,List.length_map]
    change (A.template false v).length = 5 ∨ (A.template false v).length = 6 ∨
      (A.template false v).length = 7
    revert v
    decide +kernel
  · simp only [CappedAnnulus.rows,CappedAnnulus.star,List.length_map]
    change (A.template true v).length = 5 ∨ (A.template true v).length = 6 ∨
      (A.template true v).length = 7
    revert v
    decide +kernel
  · exact Or.inr (Or.inl rfl)

theorem joint_quotient (n : ℕ) :
    (graph n).map (jointProject TwoChordCap.projection TwoChordCap.projection n) =
      CappedAnnulus.graph CoupledCapTemplates.collapsed CoupledCapTemplates.collapsed n :=
  CappedAnnulus.joint_map _ _ _

theorem native_steps (n : ℕ) :
    FourColor.Hypermap.PlanarBridgelessPlainPrecubic
      (TwoChordCap.clusterData.leftCarrier A n).dual ∧
    FourColor.Hypermap.PlanarBridgelessPlainPrecubic
      (TwoChordCap.clusterData.rightCarrier CoupledCapTemplates.collapsed n).dual ∧
    Nat.card (TwoChordCap.clusterData.LeftDart A n) < Nat.card (graph n).Dart ∧
    Nat.card (TwoChordCap.clusterData.RightDart CoupledCapTemplates.collapsed n) <
      Nat.card (CappedAnnulus.graph CoupledCapTemplates.collapsed A n).Dart := by
  exact ⟨TwoChordCap.clusterData.left_admissible A n,
    TwoChordCap.clusterData.right_admissible CoupledCapTemplates.collapsed n,
    (TwoChordCap.native_geometry A n).2,
    TwoChordCap.clusterData.right_strict_darts CoupledCapTemplates.collapsed n 0 1
      (by decide +kernel) (by change (0 : ℕ) < 20; decide +kernel)
      (by change (1 : ℕ) < 20; decide +kernel)⟩

end
end FourColor.TwoChordJointFamily
