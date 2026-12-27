import MettapediaFourColor.FourCycleDegreeDescent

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

local notation "o" => QuadrilateralDiagonalPorts.outerDart (X) (p) b
local notation "labels" => NativeQuadrilateralGraph.equiv (X) disk₀ simple₀ four₀

theorem ncardDegree {U : Type} (A : SimpleGraph U) (x : U)
    [Fintype (A.neighborSet x)] : (A.neighborSet x).ncard = A.degree x := by
  rw [← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree]

omit [DecidableEq V] in
theorem Smaller.native {U F : Type} [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F]
    (ih : Smaller G) (r : RotationSystem.{0, 0, 0} U F)
    (sm : NativeSimpleCore.Simple r) (geo : Geometry r)
    (strict : Nat.card r.D < Nat.card G.Dart)
    {Y : Type} (e : U ≃ Y) (j : Y ↪ V)
    (bounds : ∀ y, degree r (e.symm y) ≤ G.degree (j y)) :
    Nonempty ((rotationPrimalGraph r).Coloring Color) := by
  have less : Nat.card (rotationPrimalGraph r).Dart < Nat.card G.Dart := by
    rw [← Nat.card_congr (NativeSimpleRealization.dartEquiv r sm)]
    exact strict
  have m : Below G (rotationPrimalGraph r) := by
    refine ⟨e.toEmbedding.trans j,fun v => ?_⟩
    rw [ncardDegree, ncardDegree, NativeSimpleRealization.degree r sm]
    have l := bounds (e v)
    rw [Equiv.symm_apply_apply] at l
    exact l
  obtain ⟨c⟩ := ih _ (NativeSimpleRealization.data r sm)
    (NativeSimpleRealization.sphere r sm geo) less m
  let palette : Fin 4 ↪ Color :=
    (Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)).symm.toEmbedding
  exact ⟨(rotationPrimalGraph r).recolorOfEmbedding palette c⟩

theorem fill (minimum : ∀ v, 3 ≤ G.degree v)
    (selected : Nonempty {f // side f}) (other : Nonempty {f // ¬ side f})
    (ih : Smaller G) (i : Fin 4) : Nonempty ((rotationPrimalGraph (T i)).Coloring Color) :=
  Smaller.native (Y := NativeFaceSideRotation.Vertex (R) side) ih (T i)
    (simple rotation sphere C side cut i) (geometry rotation sphere C side cut i)
    (strict_darts rotation sphere C side cut minimum selected other i)
    (labels (o i)) ⟨Subtype.val,Subtype.val_injective⟩ (degree_le rotation sphere C side cut i)

end
end FourColor.FourCycleDescent
