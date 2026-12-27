import MettapediaFourColor.LocalPortFloodDivide

/-!
# From the presence of the wheel to a Tait colouring on the source
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open EvenWheelBoundaryReading
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

attribute [local instance] perimeterNeighbours
open FourColor.Augment.Local.Port.Wheel

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (geo : WheelGeometricDomain.Data (turn D sph uniq))
  {n k : ℕ} [NeZero k] (L : Layout n k) (d : (dual D sph).Dart)
  (degree : (dual D sph).degree d.fst = n + 5)
  (profile : ∀ i : Index n, (dual D sph).degree (petal (turn D sph uniq) d (-i)) = L.width i + 4)
  (ord : L.Ordered)


include g in
theorem colour {B : Set (Index n)} {T : Fin k → Prop}
    (pat : Pattern L B T) (allow : L.Allowed B) (ok : L.Solves B)
    (low : ∀ i, i ∉ Support (Wheel.core (dual D sph) d.fst)
      (L.z geo d degree profile ord) T → (dual D sph).degree i ≤ 6) :
    TaitColorable G := by
  obtain ⟨p,_⟩ := apply_wheel geo d degree profile ord (actual D sph uniq g geo)
    low pat allow ok (divides D sph uniq g geo L d degree profile ord)
  apply Moment.Chamber.colour (D := D) (q := fun i => PhysicalKempeBoundary.palette (p i)) sph g
  exact fun l u => p.valid (show (dual D sph).Adj (left D l) (outer D l) from
    ⟨l,rfl,rfl⟩) (PhysicalKempeBoundary.palette.injective u)

include g geo in
theorem one_five (low : ∀ i, (dual D sph).degree i ≤ 6)
    (hd : (dual D sph).degree d.fst = 5)
    (st : (dual D sph).degree d.snd = 5)
    (rest : ∀ i, (dual D sph).Adj d.fst i → i ≠ d.snd → (dual D sph).degree i ≠ 5) :
    TaitColorable G := by
  have t : ∀ i : Index 0, (dual D sph).degree (petal (turn D sph uniq) d (-i)) =
      Rim56666.shell.width i + 4 := by
    intro i
    by_cases zero : i = 0
    · subst i; exact st
    have r : Rim56666.shell.width i = 2 := by fin_cases i <;> first | contradiction | rfl
    have n : petal (turn D sph uniq) d (-i) ≠ d.snd := by
      intro e
      have c : -i = 0 := petal_injective (turn D sph uniq) d geo.cyclic (n := 0) hd e
      exact zero (neg_eq_zero.mp c)
    have z := petal_adjacent (turn D sph uniq) d (-i)
    have u := rest _ z n
    have l : 5 ≤ (dual D sph).degree (petal (turn D sph uniq) d (-i)) := geo.minimum_degree _
    have b := low (petal (turn D sph uniq) d (-i))
    rw [r]
    omega
  exact colour D sph uniq g geo _ d hd t Rim56666.order oneRun_pattern
    Rim56666.allowed Rim56666.solve (fun i _ => low i)

include g geo in
theorem three_fives (low : ∀ i, (dual D sph).degree i ≤ 6)
    (hd : (dual D sph).degree d.fst = 5)
    (t : ∀ i : Index 0, (dual D sph).degree (petal (turn D sph uniq) d (-i)) =
      if i.val ≤ 2 then 5 else 6) : TaitColorable G := by
  have p : ∀ i : Index 0, (dual D sph).degree (petal (turn D sph uniq) d (-i)) =
      Rim55566.shell.width i + 4 := by
    intro i
    rw [t]
    fin_cases i <;> rfl
  exact colour D sph uniq g geo _ d hd p Rim55566.order threeRun_pattern
    Rim55566.allowed Rim55566.solve (fun i _ => low i)

end Flood

end
end FourColor.Augment.Local.Port.Height
