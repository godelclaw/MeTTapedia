import MettapediaFourColor.StraightIsolatedLocal
import MettapediaFourColor.StraightPoleGuards
import MettapediaFourColor.StraightPoleHookStart

/-!
# Gain when the large faces are pairwise nonadjacent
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


open Surround Surround.Incidence EvenWheelBoundaryReading
variable (six : CubicDualInternallySixConnected G)
include g six


open Surround.Pay.Angle.Isolated
open Port.Wheel.Parallel.Ternary Window

/-- All six local window tests hide two neighbouring spokes.
For this use of the exchange theorem a field on the outside of
a connected triple suffices. -/
theorem pair_checks (start : EraseLow H ∨ ¬CrowdedHigh H) (fail : ¬TaitColorable G) :
    PairChecks (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  rcases start with erase|clear
  · exact ((guards_of_erase D sph g six erase fail).checks ok).paired
  have st := actual D sph shared g ok
  have h := strip_rules D sph g six (.inr clear) fail
  refine ⟨h.cov,h.guard,?_⟩
  intro n d num f works one two j hit
  let e := WheelNeighborhood.around (Port.Height.Flood.turn D sph shared) d (-j).val
  have hub : (H).degree e.fst = n + 5 := by
    have eq : e.fst = d.fst :=
      WheelNeighborhood.around_fst (Port.Height.Flood.turn D sph shared) d _
    rwa [eq]
  have hits : Matches f (fun i => (H).degree
      (petal (Port.Height.Flood.turn D sph shared) e (-i))) := by
    intro i
    dsimp only [e]
    rw [petal_turn ok d num (-j) (-i),show -j + -i = -(j+i) by abel]
    exact hit i
  have ne : (1 : Index n) ≠ 2 := by
    intro eq
    have eq' := congrArg Fin.val eq
    simp [Nat.mod_eq_of_lt (by omega : 2 < n+5),
      Nat.mod_eq_of_lt (by omega : 1 < n+5)] at eq'
  obtain ⟨_,q,_,_,proper⟩ := many_route ok e hub (multi_disks D sph shared g ok) st clear works
    ⟨1,2,ne,by simp [keeps,one],two⟩ hits
  have read : Moment.ReadsGraph D H := fun _ _ => Iff.rfl
  exact fail (read.colour sph g proper)


theorem independent_high_tait (start : EraseLow H ∨ ¬CrowdedHigh H) (apart : Independent H) :
    TaitColorable G := by
  by_contra fail
  exact impossible (geometry D sph (unique_edges D sph g six.1) g six)
    apart (pair_checks D sph g six start fail) (strip_rules D sph g six start fail)

theorem independent_high_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {r : V → F2} {U : Finset V} (state : Narrow G r U) (apart : Independent H) :
    ∃ q, Better G r q :=
  gain_of_tait g state (independent_high_tait D sph g six (.inl (erase_single D sph g all)) apart)

end
end Sphere
end FourColor.Augment.Local.Straight
