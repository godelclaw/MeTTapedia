import MettapediaFourColor.FiveCyclePairOrder

/-!
# Five actual paired-port fillings of a pentagonal shore

The source boundary determines the fold root geometrically, with either
cyclic orientation allowed. Each resulting sphere identifies the prescribed
pair, preserves every old shore edge and has two fewer darts than the disk.
Complete output fields pull back to complete source-shore fields. Recursive
admission and existence of those output fields remain separate obligations.
-/
namespace FourColor.FiveCyclePairFillings

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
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
local notation "p" => FiveCycleNativeCone.port rotation C side cut

local instance : Fintype (NativeDiskCone.Vertex (S)) :=
  FinsetCoe.fintype (NativeDiskCone.vertices (S))

def root (i : Fin 5) : Fin 5 :=
  if ∀ j, FiveCyclePairOrder.index rotation sphere C side cut j = j then i - 1 else -i - 3

abbrev dart (i : Fin 5) :=
  FiveCyclePairOrder.spoke rotation sphere C side cut (root rotation sphere C side cut i)

theorem at_apex (i : Fin 5) : (T).vertOf (dart rotation sphere C side cut i) =
    NativeDiskCone.apex (S) := FanHoleStar.spoke_source (T)
      (FiveCycleFanFillings.spoke rotation sphere C side cut 0) _

theorem five (i : Fin 5) : degree (T) ((T).vertOf (dart rotation sphere C side cut i)) = 5 := by
  rw [at_apex,EulerianSimpleColouring.degree]
  exact FiveCycleNativeCone.apex_degree rotation sphere C side cut

theorem simple (i : Fin 5) : SimpleAt (T) ((T).vertOf (dart rotation sphere C side cut i)) := by
  intro a b source target same
  apply SimpleGraph.Dart.ext
  exact Prod.ext (source.trans target.symm) same

theorem endpoints (i : Fin 5) :
    (PairHoleStar.neighbour (T) (dart rotation sphere C side cut i) 1 = p i ∧
      PairHoleStar.neighbour (T) (dart rotation sphere C side cut i) 3 = p (i + 2)) ∨
    (PairHoleStar.neighbour (T) (dart rotation sphere C side cut i) 1 = p (i + 2) ∧
      PairHoleStar.neighbour (T) (dart rotation sphere C side cut i) 3 = p i) := by
  change (FanHoleStar.neighbour (n := 5) (T) (dart rotation sphere C side cut i) 1 = p i ∧
      FanHoleStar.neighbour (n := 5) (T) (dart rotation sphere C side cut i) 3 = p (i + 2)) ∨
    (FanHoleStar.neighbour (n := 5) (T) (dart rotation sphere C side cut i) 1 = p (i + 2) ∧
      FanHoleStar.neighbour (n := 5) (T) (dart rotation sphere C side cut i) 3 = p i)
  rw [FiveCyclePairOrder.rebase,FiveCyclePairOrder.rebase,
    ← FiveCyclePairOrder.index_value,← FiveCyclePairOrder.index_value]
  by_cases forward : ∀ j, FiveCyclePairOrder.index rotation sphere C side cut j = j
  · left
    have chosen : root rotation sphere C side cut i = i - 1 := ite_eq_left forward
    rw [chosen,forward,forward]
    constructor <;> congr 1 <;> ring
  · have backward :=
      (FiveCyclePairOrder.orientations rotation sphere C side cut).resolve_left forward
    right
    have chosen : root rotation sphere C side cut i = -i - 3 := ite_eq_right forward
    rw [chosen,backward,backward]
    constructor <;> congr 1 <;> ring

theorem nonadjacent (i : Fin 5) : ¬ (rotationPrimalGraph (T)).Adj
    (PairHoleStar.neighbour (T) (dart rotation sphere C side cut i) 1)
    (PairHoleStar.neighbour (T) (dart rotation sphere C side cut i) 3) :=
  FiveCyclePairOrder.nonadjacent rotation sphere C side cut _

variable (low : ∀ v, 5 ≤ G.degree v)

include low in
theorem minimum (v : NativeDiskCone.Vertex (S)) : 4 ≤ degree (T) v := by
  rw [EulerianSimpleColouring.degree]
  exact FiveCycleConeDegree.minimum rotation sphere C side cut low v

abbrev map (i : Fin 5) := PairHoleStar.map (T) (dart rotation sphere C side cut i)
  (FiveCycleFanFillings.geometry rotation sphere C side cut)
  (five rotation sphere C side cut i) (simple rotation sphere C side cut i)
  (minimum rotation sphere C side cut low) (nonadjacent rotation sphere C side cut i)

local instance {U : Type} [DecidableEq U] (predicate : U → Prop) :
    DecidableEq {u // predicate u} :=
  Subtype.instDecidableEq

theorem spherical (i : Fin 5) : Geometry (map rotation sphere C side cut low i) :=
  PairHoleStar.spherical (T) (dart rotation sphere C side cut i)
    (FiveCycleFanFillings.geometry rotation sphere C side cut)
    (five rotation sphere C side cut i) (simple rotation sphere C side cut i)
    (minimum rotation sphere C side cut low) (nonadjacent rotation sphere C side cut i)

abbrev old (i : Fin 5) (v : NativeFaceSideRotation.Vertex rotation.toRotationSystem side) :=
  PairHoleStar.label (T) (dart rotation sphere C side cut i)
    (FiveCycleFanFillings.geometry rotation sphere C side cut)
    (five rotation sphere C side cut i) (simple rotation sphere C side cut i)
    (nonadjacent rotation sphere C side cut i) (NativeDiskCone.old (S) v)

theorem preserved (i : Fin 5) {u v : NativeFaceSideRotation.Vertex rotation.toRotationSystem side}
    (edge : (rotationPrimalGraph (S)).Adj u v) :
    (rotationPrimalGraph (map rotation sphere C side cut low i)).Adj
      (old rotation sphere C side cut i u) (old rotation sphere C side cut i v) := by
  apply PairHoleStar.preserved
  · rw [at_apex]
    exact NativeDiskCone.old_ne_apex (S) u
  · rw [at_apex]
    exact NativeDiskCone.old_ne_apex (S) v
  · rw [EulerianSimpleColouring.primal]
    exact (NativeDiskCone.old_adj (S) u v).mpr edge

theorem cone_darts (i : Fin 5) : Nat.card (map rotation sphere C side cut low i).D + 12 =
    Nat.card (H).Dart :=
  PairHoleStar.darts (T) (dart rotation sphere C side cut i)
    (FiveCycleFanFillings.geometry rotation sphere C side cut)
    (five rotation sphere C side cut i) (simple rotation sphere C side cut i)
    (minimum rotation sphere C side cut low) (nonadjacent rotation sphere C side cut i)

theorem darts (i : Fin 5) : Nat.card (map rotation sphere C side cut low i).D + 2 =
    Nat.card (S).D := by
  have before := FiveCycleNativeCone.darts rotation sphere C side cut
  have after := cone_darts rotation sphere C side cut low i
  omega

theorem strict_darts (selected : Nonempty {f // side f})
    (other : Nonempty {f // ¬ side f}) (i : Fin 5) :
    Nat.card (map rotation sphere C side cut low i).D < Nat.card G.Dart := by
  have budget := FiveCycleNativeDisk.boundary_budget rotation sphere C side cut 5 low selected other
  have after := darts rotation sphere C side cut low i
  omega

def nativeColour {Palette : Type*} (i : Fin 5)
    (colour : (rotationPrimalGraph (map rotation sphere C side cut low i)).Coloring Palette) :
    (rotationPrimalGraph (S)).Coloring Palette :=
  .mk (fun v => colour (old rotation sphere C side cut i v))
    (fun edge => colour.valid (preserved rotation sphere C side cut low i edge))

def sourceColour {Palette : Type*} (i : Fin 5)
    (colour : (rotationPrimalGraph (map rotation sphere C side cut low i)).Coloring Palette) :
    (G.induce (CycleFaceShores.left rotation (InducedFiveCycleShores.walk C) side : Set V)).Coloring
      Palette := FiveCycleNativeDisk.shoreColouring rotation sphere C side cut
        (nativeColour rotation sphere C side cut low i colour)

theorem at_port {Palette : Type*} (i : Fin 5)
    (colour : (rotationPrimalGraph (map rotation sphere C side cut low i)).Coloring Palette)
    (j : Fin 5) : sourceColour rotation sphere C side cut low i colour
      (FiveCycleOrderedInterface.point rotation C side j) =
        colour (old rotation sphere C side cut i
          (FiveCycleNativePorts.port rotation C side cut j)) :=
  congrArg (fun v => colour (old rotation sphere C side cut i v))
    (FiveCycleOrderedInterface.inverse_port rotation sphere C side cut j)

theorem paired_labels (i : Fin 5) :
    old rotation sphere C side cut i (FiveCycleNativePorts.port rotation C side cut i) =
    old rotation sphere C side cut i (FiveCycleNativePorts.port rotation C side cut (i + 2)) := by
  let q := PairHoleStar.label (T) (dart rotation sphere C side cut i)
    (FiveCycleFanFillings.geometry rotation sphere C side cut)
    (five rotation sphere C side cut i) (simple rotation sphere C side cut i)
    (nonadjacent rotation sphere C side cut i)
  have paired := PairHoleStar.paired (T) (dart rotation sphere C side cut i)
    (FiveCycleFanFillings.geometry rotation sphere C side cut)
    (five rotation sphere C side cut i) (simple rotation sphere C side cut i)
    (nonadjacent rotation sphere C side cut i)
  rcases endpoints rotation sphere C side cut i with ⟨first,second⟩ | ⟨first,second⟩
  · exact (congrArg q first).symm.trans (paired.trans (congrArg q second))
  · exact ((congrArg q first).symm.trans (paired.trans (congrArg q second))).symm

theorem pair_equal {Palette : Type*} (i : Fin 5)
    (colour : (rotationPrimalGraph (map rotation sphere C side cut low i)).Coloring Palette) :
    sourceColour rotation sphere C side cut low i colour
      (FiveCycleOrderedInterface.point rotation C side i) =
    sourceColour rotation sphere C side cut low i colour
      (FiveCycleOrderedInterface.point rotation C side (i + 2)) := by
  exact (at_port rotation sphere C side cut low i colour i).trans
    ((congrArg colour (paired_labels rotation sphere C side cut i)).trans
      (at_port rotation sphere C side cut low i colour (i + 2)).symm)

end
end FourColor.FiveCyclePairFillings
