import MettapediaFourColor.TernaryJunctionBoundary
import MettapediaFourColor.TwoChordJointFamily

/-!
# An independently defined class with unbounded branching

Trees describe geometry: five earlier cap shapes and one ternary mesh
constructor. Their definitions contain no colourings or successful
reduction histories. A separate structural induction supplies one complete
witness in either ordered boundary mode. A locked cap closes the far end
through an annulus of arbitrary length.
-/

namespace FourColor.TernaryCapTree

open SimpleGraph Color CapModeWitness CappedAnnulus
set_option backward.isDefEq.respectTransparency false

inductive Leaf
  | old (kind : MixedCapFamily.Kind)
  | locked
  deriving DecidableEq
inductive Tree
  | leaf (kind : Leaf)
  | node (left middle right : Tree)
  deriving DecidableEq

def junctions : Tree → ℕ
  | .leaf _ => 0
  | .node l m r => 1+junctions l+junctions m+junctions r

noncomputable section

def cap : Tree → Bool → CapData
  | .leaf (.old k),_ => MixedCapFamily.cap k
  | .leaf .locked,_ => TwoChordCap.certified
  | .node l m r,mode => TernaryJunctionBoundary.cap (cap l true) (cap m true) (cap r false) mode

/-- Complete fields, rather than independent port supports, are composed. -/
def witness : (tree : Tree) → (mode : Bool) → Witness (cap tree mode) mode
  | .leaf (.old k),mode => CapModeWitness.old k mode
  | .leaf .locked,mode => CapModeWitness.locked mode
  | .node l m r,mode => TernaryJunctionBoundary.witness mode
      (witness l true) (witness m true) (witness r false)

def lockedLeaf : Tree := .leaf .locked
def chain : ℕ → Tree
  | 0 => lockedLeaf
  | n+1 => .node (chain n) lockedLeaf lockedLeaf
def bush : ℕ → Tree
  | 0 => lockedLeaf
  | n+1 => .node (bush n) (bush n) (bush n)

theorem chain_junctions (n : ℕ) : junctions (chain n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [chain,junctions,ih,lockedLeaf]; omega

theorem chain_size (n : ℕ) (mode : Bool) : (cap (chain n) mode).size = 28+282*n := by
  induction n generalizing mode with
  | zero => rfl
  | succ n ih =>
    change (TernaryJunctionBoundary.cap (cap (chain n) true)
      TwoChordCap.certified TwoChordCap.certified mode).size = _
    rw [TernaryJunctionBoundary.size,ih]
    change 226+(28+282*n)+28+28 = 28+282*(n+1)
    omega

theorem bush_grows (n : ℕ) : n ≤ junctions (bush n) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => change n+1 ≤ 1+junctions (bush n)+junctions (bush n)+junctions (bush n); omega

def rightField (mode : Bool) (n : ℕ) : TwoChordCap.certified.graph.Coloring Color :=
  .mk (fun v => (TwoChordReflectedModes.capField (!mode) v)+TwoChordJointFamily.shift
      (BinaryBoundaryAnnulus.phase n)) (fun edge same =>
    (TwoChordReflectedModes.capField (!mode)).valid edge (add_right_cancel same))

theorem right_profile (mode : Bool) (n : ℕ) (v : TwoChordCap.Cap) (c : Column)
    (attached : TwoChordCap.certified.attach true v c) :
    rightField mode n v = BinaryBoundaryAnnulus.constant (!(BinaryBoundaryAnnulus.phase n)) ∨
      rightField mode n v = BinaryBoundaryAnnulus.signal (!(BinaryBoundaryAnnulus.phase n))
        (signal mode (BinaryBoundaryAnnulus.freeIndex c)) := by
  have source := TwoChordReflectedModes.boundary_profile (!mode) v
    (TwoChordJointFamily.reflect c) (TwoChordJointFamily.reflected_attachment v c attached)
  rcases source with same | same
  · change TwoChordReflectedModes.capField (!mode) v+_ = _ ∨ _
    rw [same,TwoChordJointFamily.shifted_rigid]
    exact Or.inl rfl
  · have reflected : signal (!mode) (BinaryBoundaryAnnulus.freeIndex (TwoChordJointFamily.reflect c)) =
        signal mode (BinaryBoundaryAnnulus.freeIndex c) := by
      rw [TwoChordJointFamily.reflected_index]
      exact TwoChordReflectedModes.reflected_signal mode _
    apply Or.inr
    change TwoChordReflectedModes.capField (!mode) v+_ = _
    rw [same]
    exact (congrArg (fun x : Color => x+TwoChordJointFamily.shift (BinaryBoundaryAnnulus.phase n))
      reflected).trans (TwoChordJointFamily.shifted_signal (BinaryBoundaryAnnulus.phase n) _)

def graph (tree : Tree) (mode : Bool) (n : ℕ) :
    SimpleGraph (CappedAnnulus.Vertex (cap tree mode) TwoChordCap.certified n) :=
  CappedAnnulus.graph (cap tree mode) TwoChordCap.certified n
instance (tree : Tree) (mode : Bool) (n : ℕ) : DecidableRel (graph tree mode n).Adj :=
  inferInstanceAs (DecidableRel (CappedAnnulus.graph (cap tree mode) TwoChordCap.certified n).Adj)

def colouring (tree : Tree) (mode : Bool) (n : ℕ) : (graph tree mode n).Coloring Color :=
  BinaryBoundaryAnnulus.assemble (signal mode) (TwoChordReflectedModes.signal_binary mode)
    (cap tree mode) TwoChordCap.certified (witness tree mode).field (rightField mode n) n
      (witness tree mode).boundary (right_profile mode n)

theorem sphere (tree : Tree) (mode : Bool) (n : ℕ) :
    SphericalSixStarSupply.Sphere (graph tree mode n)
      (CappedAnnulus.rotation (cap tree mode) TwoChordCap.certified n) := CappedAnnulus.sphere _ _ _

theorem chain_vertices (j : ℕ) (mode : Bool) (n : ℕ) :
    Fintype.card (CappedAnnulus.Vertex (cap (chain j) mode) TwoChordCap.certified n) =
      72+282*j+16*n := by
  rw [CappedAnnulus.vertex_count]
  change (cap (chain j) mode).size+28+16*(n+1) = _
  rw [chain_size]
  omega

theorem arbitrarily_many_junctions (bound : ℕ) : ∃ tree : Tree,
    bound < junctions tree ∧ Nonempty ((graph tree false 0).Coloring Color) :=
  ⟨chain (bound+1),by rw [chain_junctions]; omega,⟨colouring _ _ _⟩⟩

end
end FourColor.TernaryCapTree
