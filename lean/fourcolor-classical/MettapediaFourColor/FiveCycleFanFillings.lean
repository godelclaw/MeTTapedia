import MettapediaFourColor.FiveCycleOrderedInterface
import MettapediaFourColor.FanHoleSite
import MettapediaFourColor.TriangularFlipEar

/-!
# Five source-rooted fan fillings with complete shore witnesses

Apply the existing native pentagonal fan to the artificial cone apex.
Every original shore vertex is retained literally. For each of the five
named source roots, the resulting spherical map has exactly four more
darts than the disk and strictly fewer than the original source. Every
complete colouring pulls back to the whole shore, and its chosen root
has a different colour from every other boundary vertex. Recursive cap
admission and compatibility of the two shore fields remain separate.
-/
namespace FourColor.FiveCycleFanFillings

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open TriangularDiskDouble EulerianSphere TriangularFlip

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (C : cycleGraph 5 ↪g G) (side : OrbitFace rotation.toRotationSystem → Prop)
  (cut : NativeFaceSideRotation.Cut rotation.toRotationSystem side (FiveCycleNativeDisk.cut C))

local notation "R" => rotation.toRotationSystem
local notation "S" => FiveCycleNativeDisk.raw rotation C side cut
local notation "H" => FiveCycleNativeCone.graph rotation C side cut
local notation "r" => FiveCycleNativeCone.data rotation sphere C side cut
local notation "T" =>
  SimpleGraphDartRotation.Data.toRotationSystem
    (FiveCycleNativeCone.graph rotation C side cut)
    (FiveCycleNativeCone.data rotation sphere C side cut)

local instance : Fintype (NativeDiskCone.Vertex (S)) :=
  FinsetCoe.fintype (NativeDiskCone.vertices (S))

def spoke (i : Fin 5) : (T).D :=
  ⟨(NativeDiskCone.apex (S),FiveCycleNativeCone.port rotation C side cut i),
    FiveCycleNativeCone.apex_ports rotation sphere C side cut i⟩

theorem spoke_at (i : Fin 5) : (T).vertOf (spoke rotation sphere C side cut i) =
    NativeDiskCone.apex (S) := rfl

theorem geometry : Geometry (T) :=
  EulerianSphere.ofSimple (r) (FiveCycleNativeCone.spherical rotation sphere C side cut)

theorem five (i : Fin 5) : degree (T) ((T).vertOf (spoke rotation sphere C side cut i)) = 5 := by
  rw [spoke_at,EulerianSimpleColouring.degree]
  exact FiveCycleNativeCone.apex_degree rotation sphere C side cut

theorem simple (i : Fin 5) : SimpleAt (T) ((T).vertOf (spoke rotation sphere C side cut i)) := by
  intro a b source target same
  apply SimpleGraph.Dart.ext
  exact Prod.ext (source.trans target.symm) same

theorem boundary (i : Fin 5) :
    Function.Injective (FanHoleStar.neighbour (n := 5) (T)
      (spoke rotation sphere C side cut i)) :=
  fan_boundary (T) (spoke rotation sphere C side cut i)
    (geometry rotation sphere C side cut) (Or.inl rfl)
    (five rotation sphere C side cut i) (simple rotation sphere C side cut i)

abbrev Vertex (i : Fin 5) := FanHoleStar.FillVertex (T) (spoke rotation sphere C side cut i)
abbrev Edge (i : Fin 5) := FanHoleStar.FillEdge (n := 5) (T) (spoke rotation sphere C side cut i)
abbrev map (i : Fin 5) := FanHoleStar.filled (n := 5) (T)
  (spoke rotation sphere C side cut i) (geometry rotation sphere C side cut)
  (five rotation sphere C side cut i) (Or.inl rfl) (boundary rotation sphere C side cut i)

local instance (i : Fin 5) : DecidableEq (Vertex rotation sphere C side cut i) :=
  Subtype.instDecidableEq
local instance (i : Fin 5) : DecidableEq (Edge rotation sphere C side cut i) :=
  Subtype.instDecidableEq

theorem spherical (i : Fin 5) : Geometry (map rotation sphere C side cut i) :=
  FanHoleStar.sphere_filled (T) (spoke rotation sphere C side cut i)
    (geometry rotation sphere C side cut) (five rotation sphere C side cut i)
    (Or.inl rfl) (boundary rotation sphere C side cut i)

def old (i : Fin 5) (v : NativeFaceSideRotation.Vertex (R) side) :
    Vertex rotation sphere C side cut i :=
  ⟨NativeDiskCone.old (S) v,NativeDiskCone.old_ne_apex (S) v⟩

theorem old_injective (i : Fin 5) : Function.Injective (old rotation sphere C side cut i) := by
  intro u v same
  exact NativeDiskCone.old_injective (S) (congrArg Subtype.val same)

theorem old_surjective (i : Fin 5) : Function.Surjective (old rotation sphere C side cut i) := by
  intro v
  rcases NativeDiskCone.exhaustive (S) v.val with ⟨w,same⟩ | same
  · exact ⟨w,Subtype.ext same⟩
  · exact (v.property same).elim

theorem label_old (i : Fin 5) (v : NativeFaceSideRotation.Vertex (R) side) :
    FanHoleStar.vertexLabel (n := 5) (T) (spoke rotation sphere C side cut i)
      (NativeDiskCone.old (S) v) = old rotation sphere C side cut i v :=
  Subtype.ext (FanHoleStar.label_retained (T) (spoke rotation sphere C side cut i)
    (old rotation sphere C side cut i v))

theorem label_apex (i : Fin 5) :
    FanHoleStar.vertexLabel (n := 5) (T) (spoke rotation sphere C side cut i)
      (NativeDiskCone.apex (S)) =
      old rotation sphere C side cut i (FiveCycleNativePorts.port rotation C side cut i) := by
  apply Subtype.ext
  exact FanHoleStar.label_hub (n := 5) (T) (spoke rotation sphere C side cut i)

theorem preserved (i : Fin 5) {u v : NativeFaceSideRotation.Vertex (R) side}
    (edge : (rotationPrimalGraph (S)).Adj u v) :
    (rotationPrimalGraph (map rotation sphere C side cut i)).Adj
      (old rotation sphere C side cut i u) (old rotation sphere C side cut i v) := by
  have before : (rotationPrimalGraph (T)).Adj
      (NativeDiskCone.old (S) u) (NativeDiskCone.old (S) v) := by
    rw [EulerianSimpleColouring.primal]
    exact (NativeDiskCone.old_adj (S) u v).mpr edge
  have kept := FanHoleStar.edge_preserved_away (T) (spoke rotation sphere C side cut i)
    (geometry rotation sphere C side cut) (five rotation sphere C side cut i) (Or.inl rfl)
    (boundary rotation sphere C side cut i)
    (NativeDiskCone.old_ne_apex (S) u) (NativeDiskCone.old_ne_apex (S) v) before
  simpa only [label_old] using kept

theorem root_adjacent (i j : Fin 5) (different : i ≠ j) :
    (rotationPrimalGraph (map rotation sphere C side cut i)).Adj
      (old rotation sphere C side cut i (FiveCycleNativePorts.port rotation C side cut i))
      (old rotation sphere C side cut i (FiveCycleNativePorts.port rotation C side cut j)) := by
  have projected := FanHoleStar.dart_edge_or_equal (T) (spoke rotation sphere C side cut i)
    (geometry rotation sphere C side cut) (five rotation sphere C side cut i) (Or.inl rfl)
    (boundary rotation sphere C side cut i) (spoke rotation sphere C side cut j)
  change FanHoleStar.vertexLabel (n := 5) (T) (spoke rotation sphere C side cut i)
      (NativeDiskCone.apex (S)) =
      FanHoleStar.vertexLabel (n := 5) (T) (spoke rotation sphere C side cut i)
        (FiveCycleNativeCone.port rotation C side cut j) ∨ _ at projected
  change _ = FanHoleStar.vertexLabel (n := 5) (T) (spoke rotation sphere C side cut i)
    (NativeDiskCone.old (S) (FiveCycleNativePorts.port rotation C side cut j)) ∨ _ at projected
  have first := label_apex rotation sphere C side cut i
  have second := label_old rotation sphere C side cut i
    (FiveCycleNativePorts.port rotation C side cut j)
  rcases projected with same | edge
  · have equalOld := first.symm.trans (same.trans second)
    exact (different (FiveCycleNativePorts.port_injective rotation C side cut
      (old_injective rotation sphere C side cut i equalOld))).elim
  · exact Eq.mp (congrArg₂
      (fun a b => (rotationPrimalGraph (map rotation sphere C side cut i)).Adj a b)
      first second) edge

theorem cone_darts (i : Fin 5) : Nat.card (map rotation sphere C side cut i).D + 6 =
    Nat.card (H).Dart := by
  have after := FanHoleStar.filled_dart_count (T) (spoke rotation sphere C side cut i)
    (geometry rotation sphere C side cut) (five rotation sphere C side cut i) (Or.inl rfl)
    (boundary rotation sphere C side cut i)
  simp only [Fintype.card_eq_nat_card] at after
  change Nat.card (map rotation sphere C side cut i).D + 6 = Nat.card (H).Dart at after
  exact after

theorem darts (i : Fin 5) : Nat.card (map rotation sphere C side cut i).D =
    Nat.card (S).D + 4 := by
  have after := cone_darts rotation sphere C side cut i
  have before := FiveCycleNativeCone.darts rotation sphere C side cut
  omega

theorem strict_cone (i : Fin 5) : Nat.card (map rotation sphere C side cut i).D <
    Nat.card (H).Dart := by
  have after := cone_darts rotation sphere C side cut i
  omega

/-- Geometry and strict size of this specified filling; no witness or admission choice is stored. -/
def StrictFilling (parentDarts : ℕ) (i : Fin 5) : Prop :=
  Geometry (map rotation sphere C side cut i) ∧
    Nat.card (map rotation sphere C side cut i).D < parentDarts

theorem strict_filling (parentDarts : ℕ) (smaller : Nat.card (H).Dart < parentDarts)
    (i : Fin 5) : StrictFilling rotation sphere C side cut parentDarts i :=
  ⟨spherical rotation sphere C side cut i,
    (strict_cone rotation sphere C side cut i).trans smaller⟩

theorem strict_darts (low : ∀ v, 3 ≤ G.degree v)
    (selected : Nonempty {f // side f}) (other : Nonempty {f // ¬ side f}) (i : Fin 5) :
    Nat.card (map rotation sphere C side cut i).D < Nat.card G.Dart := by
  have budget := FiveCycleNativeDisk.boundary_budget rotation sphere C side cut 3 low
    selected other
  rw [darts rotation sphere C side cut i]
  omega

def nativeColour {Palette : Type*} (i : Fin 5)
    (colour : (rotationPrimalGraph (map rotation sphere C side cut i)).Coloring Palette) :
    (rotationPrimalGraph (S)).Coloring Palette :=
  .mk (fun v => colour (old rotation sphere C side cut i v))
    (fun edge => colour.valid (preserved rotation sphere C side cut i edge))

def sourceColour {Palette : Type*} (i : Fin 5)
    (colour : (rotationPrimalGraph (map rotation sphere C side cut i)).Coloring Palette) :
    (G.induce (CycleFaceShores.left rotation (InducedFiveCycleShores.walk C) side : Set V)).Coloring
      Palette :=
  FiveCycleNativeDisk.shoreColouring rotation sphere C side cut
    (nativeColour rotation sphere C side cut i colour)

theorem at_port {Palette : Type*} (i : Fin 5)
    (colour : (rotationPrimalGraph (map rotation sphere C side cut i)).Coloring Palette)
    (j : Fin 5) :
    sourceColour rotation sphere C side cut i colour
      (FiveCycleOrderedInterface.point rotation C side j) =
        colour (old rotation sphere C side cut i
          (FiveCycleNativePorts.port rotation C side cut j)) := by
  exact congrArg (fun v => colour (old rotation sphere C side cut i v))
    (FiveCycleOrderedInterface.inverse_port rotation sphere C side cut j)

theorem root_different {Palette : Type*} (i : Fin 5)
    (colour : (rotationPrimalGraph (map rotation sphere C side cut i)).Coloring Palette)
    (j : Fin 5) (different : i ≠ j) :
    sourceColour rotation sphere C side cut i colour
      (FiveCycleOrderedInterface.point rotation C side i) ≠
    sourceColour rotation sphere C side cut i colour
      (FiveCycleOrderedInterface.point rotation C side j) := by
  rw [at_port,at_port]
  exact colour.valid (root_adjacent rotation sphere C side cut i j different)

end
end FourColor.FiveCycleFanFillings
