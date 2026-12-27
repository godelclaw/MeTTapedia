import MettapediaFourColor.LocalPortFloodPressure

/-!
# Euler counts the available directions exactly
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


include g six in
theorem direction_balance :
    (Fives (dual D sph)).card + 6 * (LargeFaces (dual D sph)).card =
    (Directions (dual D sph)).card + 12 := by
  let R := D.toRotationSystem
  let H := dual D sph
  let u := unique_edges D sph g six.1
  let geo := geometry D sph u g six
  have point (p : Face D) :
      H.degree p + (if H.degree p = 5 then 1 else 0) + (if 7 ≤ H.degree p then 6 else 0) =
      6 + (if 7 ≤ H.degree p then H.degree p else 0) := by
    have low : 5 ≤ H.degree p := geo.minimum_degree p
    split_ifs <;> omega
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun p _ => point p)
  have size : ∑ p, H.degree p = Fintype.card R.D :=
    (Finset.sum_congr rfl fun p _ => dual_degree D sph u p).trans
      (sum_card_orbitFaceDarts_eq_card_darts R)
  have places : (Directions H).card = ∑ p ∈ LargeFaces H, H.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree H p
  simp only [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,mul_one,size] at total
  change Fintype.card R.D + (Fives H).card + (LargeFaces H).card * 6 =
    Fintype.card (Face D) * 6 + ∑ p ∈ LargeFaces H, H.degree p at total
  have h := R.card_darts_eq_three_times_card_vertices sph.spherical.cubic
  have e := R.card_darts_eq_twice_card_edges
  have a := sph.spherical.euler
  have same : Fintype.card (Face D) = Fintype.card (OrbitFace D.toRotationSystem) := rfl
  change (Fives H).card + 6 * (LargeFaces H).card = (Directions H).card + 12
  rw [places]
  omega

end Flood

end
end FourColor.Augment.Local.Port.Height
