import MettapediaFourColor.StarImage

/-!
# A smaller simple sphere on retained vertices for either diagonal
-/
namespace FourColor.FourCycleDescent

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open TriangularDiskDouble EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (C : cycleGraph 4 ↪g G) (side : OrbitFace rotation.toRotationSystem → Prop)
  (cut : NativeFaceSideRotation.Cut rotation.toRotationSystem side (FourCycleNativeDisk.cut C))

local instance : DecidableEq (NativeFaceSideRotation.Vertex rotation.toRotationSystem side) :=
  Subtype.instDecidableEq
local instance : DecidableEq (EulerianDartDeletion.Edge rotation.toRotationSystem
    (NativeFaceSideRotation.keep rotation.toRotationSystem side)) := Subtype.instDecidableEq

open FourCycleOrderedFillings

local notation "R" => rotation.toRotationSystem
local notation "X" => raw rotation C side cut
local notation "disk₀" => FourCycleNativeDisk.disk rotation sphere C side cut
local notation "simple₀" => FourCycleNativeDisk.simple rotation C side cut
local notation "four₀" => FourCycleFilledShore.four rotation sphere C side cut
local notation "p" => ports rotation C side cut
local notation "b" => boundary_ports rotation sphere C side cut
local notation "chi" => port_edges rotation sphere C side cut
local notation "T" => filling rotation sphere C side cut
local notation "pt" => QuadrilateralFillingDegrees.point (X) disk₀ simple₀ four₀ (p) b

/-- The vertex injection controls each original degree separately. -/
def Below {U W : Type} (A : SimpleGraph U) (B : SimpleGraph W) : Prop :=
  ∃ e : W ↪ U, ∀ w, (B.neighborSet w).ncard ≤ (A.neighborSet (e w)).ncard

def Smaller {U : Type} (A : SimpleGraph U) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W)
    (r : Data B), SphericalSixStarSupply.Sphere B r →
    Nat.card B.Dart < Nat.card A.Dart → Below A B → B.Colorable 4

/-- Old edges between two vertices still large after the operation
must survive. Extra edges between them are allowed. -/
def KeepsLargeEdges {U W : Type} (A : SimpleGraph U) (B : SimpleGraph W) (j : W ↪ U) : Prop :=
  ∀ x y, 7 ≤ (B.neighborSet x).ncard → 7 ≤ (B.neighborSet y).ncard →
    A.Adj (j x) (j y) → B.Adj x y

/-- Only large vertices need to remain large under the injection.
This includes contracting a low vertex into a large one. -/
def KeepsLarge {U W : Type} (A : SimpleGraph U) (B : SimpleGraph W) : Prop :=
  ∃ j : W ↪ U, (∀ v, 7 ≤ (B.neighborSet v).ncard → 7 ≤ (A.neighborSet (j v)).ncard) ∧
    KeepsLargeEdges A B j

/-- At each short cut the same injection controls both degrees and adjacencies. -/
def EdgeSmaller {U : Type} (A : SimpleGraph U) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W)
    (r : Data B), SphericalSixStarSupply.Sphere B r →
    Nat.card B.Dart < Nat.card A.Dart → ∀ e : W ↪ U,
    (∀ v, (B.neighborSet v).ncard ≤ (A.neighborSet (e v)).ncard) →
    KeepsLargeEdges A B e → B.Colorable 4

/-- Large neighbours of a lost centre stay on a short boundary. -/
def StarSmaller {U : Type} (A : SimpleGraph U) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W)
    (r : Data B), SphericalSixStarSupply.Sphere B r →
    Nat.card B.Dart < Nat.card A.Dart → ∀ e : W ↪ U,
    (∀ v, (B.neighborSet v).ncard ≤ (A.neighborSet (e v)).ncard) →
    KeepsLargeEdges A B e → Tracks A B e → B.Colorable 4

theorem EdgeSmaller.with_stars {U : Type} {A : SimpleGraph U} (h : EdgeSmaller A) :
    StarSmaller A := fun B t s l e bound keep _ => h B t s l e bound keep

theorem Smaller.with_edges {U : Type} {A : SimpleGraph U} (h : Smaller A) : EdgeSmaller A :=
  fun B t s l e bound _ => h B t s l ⟨e,bound⟩

local notation "o" => QuadrilateralDiagonalPorts.outerDart (X) (p) b
local notation "labels" => NativeQuadrilateralGraph.equiv (X) disk₀ simple₀ four₀

theorem ncardDegree {U : Type} (A : SimpleGraph U) (x : U)
    [Fintype (A.neighborSet x)] : (A.neighborSet x).ncard = A.degree x := by
  rw [← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree]

omit [DecidableEq V] in
theorem StarSmaller.native {U F : Type} [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F]
    (ih : StarSmaller G) (r : RotationSystem.{0, 0, 0} U F)
    (sm : NativeSimpleCore.Simple r) (geo : Geometry r)
    (strict : Nat.card r.D < Nat.card G.Dart)
    {Y : Type} (e : U ≃ Y) (j : Y ↪ V)
    (fringe : Fringe G j)
    (bounds : ∀ y, degree r (e.symm y) ≤ G.degree (j y))
    (keep : ∀ x y, G.Adj (j (e x)) (j (e y)) → (rotationPrimalGraph r).Adj x y) :
    Nonempty ((rotationPrimalGraph r).Coloring Color) := by
  have less : Nat.card (rotationPrimalGraph r).Dart < Nat.card G.Dart := by
    rw [← Nat.card_congr (NativeSimpleRealization.dartEquiv r sm)]
    exact strict
  have m (v : U) : ((rotationPrimalGraph r).neighborSet v).ncard ≤
      (G.neighborSet (j (e v))).ncard := by
    rw [ncardDegree, ncardDegree, NativeSimpleRealization.degree r sm]
    have l := bounds (e v)
    rw [Equiv.symm_apply_apply] at l
    exact l
  obtain ⟨c⟩ := ih _ (NativeSimpleRealization.data r sm)
    (NativeSimpleRealization.sphere r sm geo) less (e.toEmbedding.trans j) m
    (fun x y _ _ => keep x y) ((fringe.relabel e).tracks keep)
  let palette : Fin 4 ↪ Color :=
    (Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)).symm.toEmbedding
  exact ⟨(rotationPrimalGraph r).recolorOfEmbedding palette c⟩

include sphere C cut in
theorem four_fringe : Fringe G (⟨Subtype.val,Subtype.val_injective⟩ :
    NativeFaceSideRotation.Vertex (R) side ↪ V) := by
  let walk := InducedFourCycleShores.walk C
  have split := FourCycleNativeDisk.graph_cut rotation C side cut
  refine fringe_shore (CycleFaceShores.cover rotation sphere walk side) ?_
    (fun ⦃_ _⦄ => CycleFaceShores.no_cross rotation sphere walk side split) ?_
  · rw [CycleFaceShores.intersection rotation sphere walk side split,
      show CycleFaceShores.rim walk = _ from InducedFourCycleShores.rim C]
    exact Finset.card_image_le.trans (by simp)
  intro x
  let e := FourCycleNativeDisk.graphIso rotation sphere C side cut
  exact ⟨fun m => ⟨e.symm ⟨x,m⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact (e y).property⟩

theorem fill (minimum : ∀ v, 3 ≤ G.degree v)
    (selected : Nonempty {f // side f}) (other : Nonempty {f // ¬ side f})
    (ih : StarSmaller G) (i : Fin 4) : Nonempty ((rotationPrimalGraph (T i)).Coloring Color) :=
  StarSmaller.native (Y := NativeFaceSideRotation.Vertex (R) side) ih (T i)
    (simple rotation sphere C side cut i) (geometry rotation sphere C side cut i)
    (strict_darts rotation sphere C side cut minimum selected other i)
    (labels (o i)) ⟨Subtype.val,Subtype.val_injective⟩ (four_fringe rotation sphere C side cut)
    (degree_le rotation sphere C side cut i)
    (by
      intro x y adj
      apply (NativeQuadrilateralGraph.iso (X) disk₀ simple₀ four₀ (o i)).map_rel_iff.mp
      exact Or.inl ((FourCycleNativeDisk.graphIso rotation sphere C side cut).map_rel_iff.mp adj))

end
end FourColor.FourCycleDescent
