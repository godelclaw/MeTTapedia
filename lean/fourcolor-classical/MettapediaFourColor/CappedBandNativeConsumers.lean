import MettapediaFourColor.CappedBandTwist
import MettapediaFourColor.PentagonalWheelDisk
import MettapediaFourColor.IcosahedralDisk

/-!
# Native band shortening with two distinct cap constructions

The cap rotations, complete boundaries and ordered seams are independently
proved in the two disk modules. The second family retains a whole open
icosahedral cap at one end. Every length has spherical geometry and one
pointwise-cap-preserving reconstruction. Full-period shortening removes
300 darts; twist-compensated pair shortening removes 60 darts.
-/
namespace FourColor.CappedBandNativeConsumers
open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open IndexedTriangularDisk CappedBand EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

def cycle : Perm (Fin 5) := finRotate 5
theorem noFixed : ∀ i, cycle i ≠ i := by decide +kernel
theorem period : ∀ i, (cycle^[5]) i = i := by decide +kernel

namespace Wheels
abbrev V (_ : Bool) := Fin 6
abbrev E (_ : Bool) := PentagonalWheelDisk.graph.edgeSet
def data (_ : Bool) : RotationSystem (Fin 6) PentagonalWheelDisk.graph.edgeSet :=
  PentagonalWheelDisk.rotation.toRotationSystem

def caps (side : Bool) : Cap (data side) (capStep cycle side) := by
  cases side
  · exact PentagonalWheelDisk.cap
  · exact PentagonalWheelDisk.backwards

abbrev sphere (k : ℕ) := system cycle data caps k 0 noFixed
theorem geometry (k : ℕ) : Geometry (sphere k) :=
  CappedBand.geometry cycle data caps k 0 noFixed

def lift {α : Type*} (k : ℕ)
    (C : (primal cycle data caps 0 noFixed k).Coloring α) :
    (primal cycle data caps 0 noFixed (k+10)).Coloring α :=
  colouring cycle data caps 0 noFixed k 5 period C

theorem cap_fixed {α : Type*} (k : ℕ)
    (C : (primal cycle data caps 0 noFixed k).Coloring α) (side : Bool) (v : Fin 6) :
    lift k C (.inl ⟨side,v⟩) = C (.inl ⟨side,v⟩) := rfl

theorem dart_drop (k : ℕ) : Fintype.card (sphere k).D+300 = Fintype.card (sphere (k+10)).D := by
  simpa only [Fintype.card_fin,Nat.reduceMul] using
    exact_dart_drop cycle data caps 0 noFixed k 5

theorem strict (k : ℕ) : Fintype.card (sphere k).D < Fintype.card (sphere (k+10)).D :=
  strict_darts cycle data caps 0 noFixed k 5 (by decide)

abbrev pairTarget (k : ℕ) := system cycle data (CappedBandTwist.twisted cycle data caps 1)
  k 0 noFixed

theorem pair_geometry (k : ℕ) : Geometry (pairTarget k) :=
  CappedBandTwist.target_geometry cycle data caps 0 noFixed k 1

def pairLift {α : Type*} (k : ℕ)
    (C : (primal cycle data (CappedBandTwist.twisted cycle data caps 1) 0 noFixed k).Coloring α) :
    (primal cycle data caps 0 noFixed (k+2)).Coloring α :=
  CappedBandTwist.colouring cycle data caps 0 noFixed k 1 C

theorem pair_cap_fixed {α : Type*} (k : ℕ)
    (C : (primal cycle data (CappedBandTwist.twisted cycle data caps 1) 0 noFixed k).Coloring α)
    (side : Bool) (v : V side) :
    pairLift k C (.inl ⟨side,v⟩) = C (.inl ⟨side,v⟩) := rfl

theorem pair_dart_drop (k : ℕ) :
    Fintype.card (pairTarget k).D+60 = Fintype.card (sphere (k+2)).D := by
  simpa only [Fintype.card_fin,Nat.reduceMul] using
    CappedBandTwist.exact_dart_drop cycle data caps 0 noFixed k 1

theorem pair_strict (k : ℕ) :
    Fintype.card (pairTarget k).D < Fintype.card (sphere (k+2)).D :=
  CappedBandTwist.strict_darts cycle data caps 0 noFixed k 1 (by decide)
end Wheels

namespace Asymmetric
def V : Bool → Type | false => Fin 6 | true => Fin 11
def E : Bool → Type
  | false => PentagonalWheelDisk.graph.edgeSet
  | true => IcosahedralDisk.graph.edgeSet

instance vertexFinite (side : Bool) : Fintype (V side) := by
  cases side <;> dsimp [V] <;> infer_instance
instance vertexEq (side : Bool) : DecidableEq (V side) := by
  cases side <;> dsimp [V] <;> infer_instance
instance edgeFinite (side : Bool) : Fintype (E side) := by
  cases side <;> dsimp [E] <;> infer_instance
instance edgeEq (side : Bool) : DecidableEq (E side) := by
  cases side <;> dsimp [E] <;> infer_instance

def data (side : Bool) : RotationSystem (V side) (E side) := by
  cases side
  · exact PentagonalWheelDisk.rotation.toRotationSystem
  · exact IcosahedralDisk.rotation.toRotationSystem

def caps (side : Bool) : Cap (data side) (capStep cycle side) := by
  cases side
  · exact PentagonalWheelDisk.cap
  · exact IcosahedralDisk.backwards

abbrev sphere (k : ℕ) := system cycle data caps k 0 noFixed
theorem geometry (k : ℕ) : Geometry (sphere k) :=
  CappedBand.geometry cycle data caps k 0 noFixed

def lift {α : Type*} (k : ℕ)
    (C : (primal cycle data caps 0 noFixed k).Coloring α) :
    (primal cycle data caps 0 noFixed (k+10)).Coloring α :=
  colouring cycle data caps 0 noFixed k 5 period C

theorem cap_fixed {α : Type*} (k : ℕ)
    (C : (primal cycle data caps 0 noFixed k).Coloring α) (side : Bool) (v : V side) :
    lift k C (.inl ⟨side,v⟩) = C (.inl ⟨side,v⟩) := rfl

theorem dart_drop (k : ℕ) : Fintype.card (sphere k).D+300 = Fintype.card (sphere (k+10)).D := by
  simpa only [Fintype.card_fin,Nat.reduceMul] using
    exact_dart_drop cycle data caps 0 noFixed k 5

theorem strict (k : ℕ) : Fintype.card (sphere k).D < Fintype.card (sphere (k+10)).D :=
  strict_darts cycle data caps 0 noFixed k 5 (by decide)

abbrev pairTarget (k : ℕ) := system cycle data (CappedBandTwist.twisted cycle data caps 1)
  k 0 noFixed

theorem pair_geometry (k : ℕ) : Geometry (pairTarget k) :=
  CappedBandTwist.target_geometry cycle data caps 0 noFixed k 1

def pairLift {α : Type*} (k : ℕ)
    (C : (primal cycle data (CappedBandTwist.twisted cycle data caps 1) 0 noFixed k).Coloring α) :
    (primal cycle data caps 0 noFixed (k+2)).Coloring α :=
  CappedBandTwist.colouring cycle data caps 0 noFixed k 1 C

theorem pair_cap_fixed {α : Type*} (k : ℕ)
    (C : (primal cycle data (CappedBandTwist.twisted cycle data caps 1) 0 noFixed k).Coloring α)
    (side : Bool) (v : V side) :
    pairLift k C (.inl ⟨side,v⟩) = C (.inl ⟨side,v⟩) := rfl

theorem pair_dart_drop (k : ℕ) :
    Fintype.card (pairTarget k).D+60 = Fintype.card (sphere (k+2)).D := by
  simpa only [Fintype.card_fin,Nat.reduceMul] using
    CappedBandTwist.exact_dart_drop cycle data caps 0 noFixed k 1

theorem pair_strict (k : ℕ) :
    Fintype.card (pairTarget k).D < Fintype.card (sphere (k+2)).D :=
  CappedBandTwist.strict_darts cycle data caps 0 noFixed k 1 (by decide)
end Asymmetric

end
end FourColor.CappedBandNativeConsumers
