import MettapediaFourColor.HingeFanWord
import MettapediaFourColor.IndexedTriangularDisk
import MettapediaFourColor.NativeDiskConeCount
import MettapediaFourColor.FanHoleSite
import MettapediaFourColor.TriangularFlipEar

/-!
# Closing an indexed disk at a prescribed port

This is the fan construction of FiveCycleFanFillings on an arbitrary
simple indexed disk. A temporary cone determines the rotation of the
two new diagonals. The colour of the chosen port is private to that
port on the rim, even when the disk has chords.
-/
namespace FourColor.FiveRingReturn.FanDisk

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open TriangularDiskDouble EulerianSphere TriangularFlip

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

open IndexedTriangularDisk FiveCylinder

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {R : RotationSystem V E} {step : Equiv.Perm Column}
  (C : Cap R step) (plain : NativeSimpleCore.Simple R)

local instance : Fintype (NativeDiskCone.Vertex R) :=
  FinsetCoe.fintype (NativeDiskCone.vertices R)

include C in
theorem large : 3 ≤ Fintype.card V := by
  have count := Fintype.card_le_of_injective _ C.port.injective
  simp only [Column,Fintype.card_fin] at count
  omega

local notation "H" => NativeDiskCone.graph R
local notation "r" => NativeDiskCone.data R C.geometry plain (large C)
local notation "T" => SimpleGraphDartRotation.Data.toRotationSystem (H) (r)

def port (i : Column) := NativeDiskCone.old R (C.port i)

theorem port_injective : Function.Injective (port C) :=
  (NativeDiskCone.old_injective R).comp C.port.injective

theorem spokeEdge (i : Column) : (H).Adj (NativeDiskCone.apex R) (port C i) :=
  (NativeDiskCone.apex_adj R _).mpr (C.port_boundary i)

def spoke (i : Column) : (T).D :=
  ⟨(NativeDiskCone.apex R,port C i),
    spokeEdge C i⟩

theorem spoke_at (i : Column) : (T).vertOf (spoke C plain i) =
    NativeDiskCone.apex R := rfl

theorem geometry : Geometry (T) :=
  EulerianSphere.ofSimple (r) (NativeDiskCone.sphere R C.geometry plain (large C))

theorem five (i : Column) : degree (T) ((T).vertOf (spoke C plain i)) = 5 := by
  rw [spoke_at,EulerianSimpleColouring.degree]
  exact ((H).degree_instance_independent _ _ _).trans
    ((NativeDiskCone.apex_degree R C.geometry).trans (C.outer_count.trans (Fintype.card_fin 5)))

theorem simple (i : Column) : SimpleAt (T) ((T).vertOf (spoke C plain i)) := by
  intro a b source target same
  apply SimpleGraph.Dart.ext
  exact Prod.ext (source.trans target.symm) same

theorem boundary (i : Column) :
    Function.Injective (FanHoleStar.neighbour (n := 5) (T)
      (spoke C plain i)) :=
  fan_boundary (T) (spoke C plain i)
    (geometry C plain) (Or.inl rfl)
    (five C plain i) (simple C plain i)

abbrev Vertex (i : Column) := FanHoleStar.FillVertex (T) (spoke C plain i)
abbrev Edge (i : Column) := FanHoleStar.FillEdge (n := 5) (T) (spoke C plain i)
abbrev map (i : Column) := FanHoleStar.filled (n := 5) (T)
  (spoke C plain i) (geometry C plain)
  (five C plain i) (Or.inl rfl) (boundary C plain i)

local instance (i : Column) : DecidableEq (Vertex C plain i) :=
  Subtype.instDecidableEq
local instance (i : Column) : DecidableEq (Edge C plain i) :=
  Subtype.instDecidableEq

theorem spherical (i : Column) : Geometry (map C plain i) :=
  FanHoleStar.sphere_filled (T) (spoke C plain i)
    (geometry C plain) (five C plain i)
    (Or.inl rfl) (boundary C plain i)

def old (i : Column) (v : V) :
    Vertex C plain i :=
  ⟨NativeDiskCone.old R v,NativeDiskCone.old_ne_apex R v⟩

theorem old_injective (i : Column) : Function.Injective (old C plain i) := by
  intro u v same
  exact NativeDiskCone.old_injective R (congrArg Subtype.val same)

theorem old_surjective (i : Column) : Function.Surjective (old C plain i) := by
  intro v
  rcases NativeDiskCone.exhaustive R v.val with ⟨w,same⟩ | same
  · exact ⟨w,Subtype.ext same⟩
  · exact (v.property same).elim

theorem label_old (i : Column) (v : V) :
    FanHoleStar.vertexLabel (n := 5) (T) (spoke C plain i)
      (NativeDiskCone.old R v) = old C plain i v :=
  Subtype.ext (FanHoleStar.label_retained (T) (spoke C plain i)
    (old C plain i v))

theorem label_apex (i : Column) :
    FanHoleStar.vertexLabel (n := 5) (T) (spoke C plain i)
      (NativeDiskCone.apex R) =
      old C plain i (C.port i) := by
  apply Subtype.ext
  exact FanHoleStar.label_hub (n := 5) (T) (spoke C plain i)

theorem preserved (i : Column) {u v : V}
    (edge : (rotationPrimalGraph R).Adj u v) :
    (rotationPrimalGraph (map C plain i)).Adj
      (old C plain i u) (old C plain i v) := by
  have before : (rotationPrimalGraph (T)).Adj
      (NativeDiskCone.old R u) (NativeDiskCone.old R v) := by
    rw [EulerianSimpleColouring.primal]
    exact (NativeDiskCone.old_adj R u v).mpr edge
  have kept := FanHoleStar.edge_preserved_away (T) (spoke C plain i)
    (geometry C plain) (five C plain i) (Or.inl rfl)
    (boundary C plain i)
    (NativeDiskCone.old_ne_apex R u) (NativeDiskCone.old_ne_apex R v) before
  simpa only [label_old] using kept

theorem root_adjacent (i j : Column) (different : i ≠ j) :
    (rotationPrimalGraph (map C plain i)).Adj
      (old C plain i (C.port i))
      (old C plain i (C.port j)) := by
  have projected := FanHoleStar.dart_edge_or_equal (T) (spoke C plain i)
    (geometry C plain) (five C plain i) (Or.inl rfl)
    (boundary C plain i) (spoke C plain j)
  change FanHoleStar.vertexLabel (n := 5) (T) (spoke C plain i)
      (NativeDiskCone.apex R) =
      FanHoleStar.vertexLabel (n := 5) (T) (spoke C plain i)
        (port C j) ∨ _ at projected
  change _ = FanHoleStar.vertexLabel (n := 5) (T) (spoke C plain i)
    (NativeDiskCone.old R (C.port j)) ∨ _ at projected
  have first := label_apex C plain i
  have second := label_old C plain i
    (C.port j)
  rcases projected with same | edge
  · have equalOld := first.symm.trans (same.trans second)
    exact (different (C.port.injective
      (old_injective C plain i equalOld))).elim
  · exact Eq.mp (congrArg₂
      (fun a b => (rotationPrimalGraph (map C plain i)).Adj a b)
      first second) edge

theorem cone_darts (i : Column) : Nat.card (map C plain i).D + 6 =
    Nat.card (H).Dart := by
  have after := FanHoleStar.filled_dart_count (T) (spoke C plain i)
    (geometry C plain) (five C plain i) (Or.inl rfl)
    (boundary C plain i)
  simp only [Fintype.card_eq_nat_card] at after
  change Nat.card (map C plain i).D + 6 = Nat.card (H).Dart at after
  exact after

theorem darts (i : Column) : Nat.card (map C plain i).D =
    Nat.card R.D + 4 := by
  have after := cone_darts C plain i
  have before := NativeDiskCone.darts R C.geometry plain (large C)
  rw [C.outer_count] at before
  simp only [Column,Nat.card_fin,Fintype.card_eq_nat_card] at before
  omega


theorem adjacent (i : Column) :
    (rotationPrimalGraph R).Adj (C.port i) (C.port (step i)) := by
  rw [← C.source_seam i,← C.target_seam i]
  exact ⟨_,rfl,rfl⟩

end
end FourColor.FiveRingReturn.FanDisk
