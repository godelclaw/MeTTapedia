import MettapediaFourColor.LocalPortFloodLongPlay

/-!
# Colour through a pair of hexagonal neighbours at any seam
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
  (six : CubicDualInternallySixConnected G)


variable (fields : WheelFields (dual D sph))


include g six fields in
theorem two_hexagons {p x s y v : Face D}
    (five : (dual D sph).degree p = 5) (pet : (dual D sph).Adj x p)
    (a : (dual D sph).Adj x s) (b : (dual D sph).Adj x y) (c : s ≠ y)
    (l : (dual D sph).degree s = 6) (r : (dual D sph).degree y = 6)
    (e : (dual D sph).Adj s v) (f : (dual D sph).Adj y v)
    (far : v ∉ Wheel.core (dual D sph) x) (ball : ExceptBall (dual D sph) v 3 x) :
    TaitColorable G := by
  let u := unique_edges D sph g six.1
  let geo := geometry D sph u g six
  let H := dual D sph
  have adj := (square geo a e f.symm b.symm (fun h => far (.inl h.symm)) c).resolve_left
    (fun h => far (.inr h))
  have low (z : Face D) (t : H.Adj x z) : H.degree z = 5 ∨ H.degree z = 6 := by
    have min : 5 ≤ H.degree z := geo.minimum_degree z
    have max : H.degree z ≤ 6 := (ball.step t).low (fun h => far (.inr (h ▸ t)))
    omega
  have go {n : ℕ} (size : H.degree x = n + 5)
      (check : ∀ w : Index n → ℕ, w 0 = 5 → w 1 = 6 → w 2 = 6 →
        (∀ i, w i = 5 ∨ w i = 6) → AcrossTwo w) : TaitColorable G := by
    obtain ⟨d,start,h,i,j⟩ := run_dart geo size five pet low a b adj l r
    have prof := check (fun t => H.degree (petal (turn D sph u) d (-t)))
      (by rwa [neg_zero]) i j
      (fun t => low _ (start ▸ petal_adjacent (turn D sph u) d (-t)))
    have sz : H.degree d.fst = n + 5 := by rwa [start]
    obtain ⟨col⟩ := long_play geo d sz prof (by rwa [start] : H.Adj d.fst s)
      (by rwa [start] : H.Adj d.fst y) c l r e f (by rwa [start]) (by rwa [start])
      (actual D sph u g geo) fields
      (fun L w ord => (disk D sph u g geo L d sz w ord).divides)
    apply Moment.Chamber.colour (D := D)
      (q := fun i => PhysicalKempeBoundary.palette (col i)) sph g
    exact fun m t => col.valid (show H.Adj (left D m) (outer D m) from
      ⟨m,rfl,rfl⟩) (PhysicalKempeBoundary.palette.injective t)
  have lower : 5 ≤ H.degree x := geo.minimum_degree x
  have upper : H.degree x ≤ 6 := ball.low (fun h => far (.inl h.symm))
  rcases (show H.degree x = 5 ∨ H.degree x = 6 by omega) with z|z
  · exact go z across_five
  exact go z across_six

end Flood

end
end FourColor.Augment.Local.Port.Height
