import MettapediaFourColor.StraightSecondGain
import MettapediaFourColor.LocalPortFloodDivide

/-!
# Spending the curvature at two specified faces
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood

attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (geo : WheelGeometricDomain.Data (Port.Height.Flood.turn D sph uniq))

local notation "H" => (dual D sph)
local notation "R" => (Port.Height.Flood.turn D sph uniq)


open GoertzelV24InducedHexCorridorTypes
variable (six : CubicDualInternallySixConnected G)
include g six

/-- All other negative curvature is discarded. -/
theorem two_cost {v w : Face D} (ne : v ≠ w)
    (hv : 7 ≤ (H).degree v) (hw : 7 ≤ (H).degree w) :
    (H).degree v + (H).degree w ≤
      (Finset.univ.filter fun p => (H).degree p = 5).card := by
  let S := D.toRotationSystem
  let u := unique_edges D sph g six.1
  let ok := geometry D sph u g six
  have point (p : Face D) :
      6 + (if p = v then (H).degree v - 6 else 0) +
        (if p = w then (H).degree w - 6 else 0) ≤
        (H).degree p + (if (H).degree p = 5 then 1 else 0) := by
    have low : 5 ≤ (H).degree p := ok.minimum_degree p
    by_cases h : p = v
    · subst p
      simp only [ne,↓reduceIte]
      omega
    by_cases e : p = w
    · subst p
      simp only [h,↓reduceIte]
      omega
    simp only [h,e,↓reduceIte]
    split <;> omega
  have total := Finset.sum_le_sum (s := Finset.univ) (fun p _ => point p)
  have size : ∑ p, (H).degree p = Fintype.card S.D :=
    (Finset.sum_congr rfl fun p _ => dual_degree D sph u p).trans
      (sum_card_orbitFaceDarts_eq_card_darts S)
  have count : (∑ p, if (H).degree p = 5 then (1 : ℕ) else 0) =
      (Finset.univ.filter fun p => (H).degree p = 5).card := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,Finset.sum_ite_eq',size,count,Finset.mem_univ,↓reduceIte] at total
  have h := S.card_darts_eq_three_times_card_vertices sph.spherical.cubic
  have e := S.card_darts_eq_twice_card_edges
  have a := sph.spherical.euler
  have same : Fintype.card (Face D) = Fintype.card (OrbitFace D.toRotationSystem) := rfl
  omega

end
end Sphere
end FourColor.Augment.Local.Straight
