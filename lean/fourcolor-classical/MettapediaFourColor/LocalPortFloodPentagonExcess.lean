import MettapediaFourColor.LocalPortFloodSharedCapacity

/-!
# Curvature remaining outside one large face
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
open GoertzelV24InducedHexCorridorTypes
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



include g six in
/-- Charge the entire excess at one specified face. Other faces of
size at least seven can only increase the number of pentagons. -/
theorem enough_fives (v : Face D) (high : 7 ≤ (dual D sph).degree v) :
    (dual D sph).degree v + 6 ≤
      (Finset.univ.filter fun p => (dual D sph).degree p = 5).card := by
  let R := D.toRotationSystem
  let H := dual D sph
  let u := unique_edges D sph g six.1
  let geo := geometry D sph u g six
  have point (p : Face D) :
      6 + (if p = v then H.degree v - 6 else 0) ≤
        H.degree p + (if H.degree p = 5 then 1 else 0) := by
    have low : 5 ≤ H.degree p := geo.minimum_degree p
    have big : 7 ≤ H.degree v := high
    by_cases h : p = v
    · subst p
      simp only [↓reduceIte]
      omega
    simp only [h,↓reduceIte]
    split <;> omega
  have total := Finset.sum_le_sum (s := Finset.univ) (fun p _ => point p)
  have size : ∑ p, H.degree p = Fintype.card R.D :=
    (Finset.sum_congr rfl fun p _ => dual_degree D sph u p).trans
      (sum_card_orbitFaceDarts_eq_card_darts R)
  have count : (∑ p, if H.degree p = 5 then (1 : ℕ) else 0) =
      (Finset.univ.filter fun p => H.degree p = 5).card := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,Finset.sum_ite_eq',size,count] at total
  simp only [Finset.mem_univ,↓reduceIte] at total
  have h := R.card_darts_eq_three_times_card_vertices sph.spherical.cubic
  have e := R.card_darts_eq_twice_card_edges
  have a := sph.spherical.euler
  change H.degree v + 6 ≤ (Finset.univ.filter fun p => H.degree p = 5).card
  have same : Fintype.card (Face D) = Fintype.card (OrbitFace D.toRotationSystem) := rfl
  have large : 7 ≤ H.degree v := high
  omega

end Flood

end
end FourColor.Augment.Local.Port.Height
