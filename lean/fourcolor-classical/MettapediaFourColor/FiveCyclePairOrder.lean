import MettapediaFourColor.FiveCycleFanFillings
import MettapediaFourColor.FiveCycleConeDegree
import MettapediaFourColor.PairHoleStar

/-!
# Source labels around an actual pentagonal cone apex

The actual vertex rotation reads the five named source ports forward or
backward. Opposite neighbours of the retained four-star are therefore
nonadjacent source ports. This geometric ordering contains no colour choice.
-/
namespace FourColor.FiveCyclePairOrder

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open TriangularDiskDouble EulerianSphere TriangularFlip
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (C : cycleGraph 5 ↪g G) (side : OrbitFace rotation.toRotationSystem → Prop)
  (cut : NativeFaceSideRotation.Cut rotation.toRotationSystem side (FiveCycleNativeDisk.cut C))

local notation "S" => FiveCycleNativeDisk.raw rotation C side cut
local notation "H" => FiveCycleNativeCone.graph rotation C side cut
local notation "T" => SimpleGraphDartRotation.Data.toRotationSystem
  (FiveCycleNativeCone.graph rotation C side cut)
  (FiveCycleNativeCone.data rotation sphere C side cut)
local notation "d" => FiveCycleFanFillings.spoke rotation sphere C side cut 0

local instance : Fintype (NativeDiskCone.Vertex (S)) :=
  FinsetCoe.fintype (NativeDiskCone.vertices (S))

abbrev spoke (i : Fin 5) := FanHoleStar.spoke (T) (d) i
abbrev neighbour (i : Fin 5) := FanHoleStar.neighbour (T) (d) i

theorem at_port (i : Fin 5) : ∃ j, FiveCycleNativeCone.port rotation C side cut j =
    neighbour rotation sphere C side cut i := by
  have edge : (H).Adj (NativeDiskCone.apex (S))
      (neighbour rotation sphere C side cut i) := by
    have native : (rotationPrimalGraph (T)).Adj ((T).vertOf (d))
        (neighbour rotation sphere C side cut i) :=
      ⟨spoke rotation sphere C side cut i,FanHoleStar.spoke_source (T) (d) i,rfl⟩
    rw [EulerianSimpleColouring.primal] at native
    change (H).Adj (NativeDiskCone.apex (S))
      (neighbour rotation sphere C side cut i) at native
    exact native
  rcases NativeDiskCone.exhaustive (S) (neighbour rotation sphere C side cut i) with
      ⟨v,same⟩ | same
  · rw [← same] at edge
    have boundary := (NativeDiskCone.apex_adj (S) v).mp edge
    obtain ⟨j,reading⟩ :=
      (FiveCycleNativePorts.boundary_iff rotation sphere C side cut v).mp boundary
    exact ⟨j,(congrArg (NativeDiskCone.old (S)) reading).trans same⟩
  · exact ((H).ne_of_adj edge same.symm).elim

def index (i : Fin 5) : Fin 5 := (at_port rotation sphere C side cut i).choose

theorem index_value (i : Fin 5) : FiveCycleNativeCone.port rotation C side cut
    (index rotation sphere C side cut i) = neighbour rotation sphere C side cut i :=
  (at_port rotation sphere C side cut i).choose_spec

theorem index_zero : index rotation sphere C side cut 0 = 0 := by
  apply FiveCycleNativeCone.port_injective rotation C side cut
  exact index_value rotation sphere C side cut 0

theorem index_injective : Function.Injective (index rotation sphere C side cut) := by
  intro i j same
  apply FiveCycleFanFillings.boundary rotation sphere C side cut 0
  exact (index_value rotation sphere C side cut i).symm.trans
    ((congrArg (FiveCycleNativeCone.port rotation C side cut) same).trans
      (index_value rotation sphere C side cut j))

theorem index_edge (i : Fin 5) : (cycleGraph 5).Adj
    (index rotation sphere C side cut i) (index rotation sphere C side cut (i + 1)) := by
  apply (FiveCycleNativeCone.port_adjacency rotation sphere C side cut _ _).mp
  rw [index_value,index_value]
  have edge := EulerianFourStar.consecutive_neighbour_edge (T)
    (FiveCycleFanFillings.geometry rotation sphere C side cut)
    (spoke rotation sphere C side cut i)
  rw [FanHoleStar.rotate (T) (d) (FiveCycleFanFillings.geometry rotation sphere C side cut)
    (FiveCycleFanFillings.five rotation sphere C side cut 0) (Or.inl rfl)] at edge
  change (rotationPrimalGraph (T)).Adj (neighbour rotation sphere C side cut i)
    (neighbour rotation sphere C side cut (i + 1)) at edge
  rwa [EulerianSimpleColouring.primal] at edge

theorem orientations : (∀ i, index rotation sphere C side cut i = i) ∨
    (∀ i, index rotation sphere C side cut i = -i) :=
  NativePentagonalBoundaryOrder.cyclic_indices _ (index_zero rotation sphere C side cut)
    (index_injective rotation sphere C side cut) (index_edge rotation sphere C side cut)

theorem advance (i : Fin 5) (k : ℕ) :
    ((T).rho ^ k) (spoke rotation sphere C side cut i) =
      spoke rotation sphere C side cut (i + (k : Fin 5)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Perm.mul_apply,ih,
      FanHoleStar.rotate (T) (d) (FiveCycleFanFillings.geometry rotation sphere C side cut)
        (FiveCycleFanFillings.five rotation sphere C side cut 0) (Or.inl rfl)]
    simp only [Nat.cast_add,Nat.cast_one,add_assoc]

theorem rebase (i j : Fin 5) : FanHoleStar.neighbour (T)
    (spoke rotation sphere C side cut i) j = neighbour rotation sphere C side cut (i + j) := by
  change (T).vertOf ((T).alpha (((T).rho ^ j.val)
    (spoke rotation sphere C side cut i))) = _
  rw [advance]
  simp only [Fin.cast_val_eq_self]
  rfl

theorem nonadjacent (i : Fin 5) : ¬ (rotationPrimalGraph (T)).Adj
    (PairHoleStar.neighbour (T) (spoke rotation sphere C side cut i) 1)
    (PairHoleStar.neighbour (T) (spoke rotation sphere C side cut i) 3) := by
  change ¬ (rotationPrimalGraph (T)).Adj
    (FanHoleStar.neighbour (n := 5) (T) (spoke rotation sphere C side cut i) 1)
    (FanHoleStar.neighbour (n := 5) (T) (spoke rotation sphere C side cut i) 3)
  rw [rebase,rebase,EulerianSimpleColouring.primal,← index_value,← index_value,
    FiveCycleNativeCone.port_adjacency rotation sphere C side cut]
  rcases orientations rotation sphere C side cut with forward | backward
  · simp only [forward,cycleGraph_adj]
    fin_cases i <;> decide
  · simp only [backward,cycleGraph_adj]
    fin_cases i <;> decide

end
end FourColor.FiveCyclePairOrder
