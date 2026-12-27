import MettapediaFourColor.StraightPoleFan
import MettapediaFourColor.LocalPortLowDegree
import MettapediaFourColor.LocalPortFloodDivide

/-!
# A three-pentagon run and two distinct large companions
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


open Port.Wheel Surround Port.Dual.Moment.Chamber
variable {r : V → F2} {U : Finset V}
  (six : CubicDualInternallySixConnected G)
  (size : 20 ≤ Fintype.card V)
  (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
include g six size all

theorem sparse (no : ¬TaitColorable G) : Surround.Sparse H := by
  intro p a b c d dp pa pb pc pd da db dc dd ab ac ad bc bd cd
  have clear := LowFaces.clear_of_failure sph g six size all no
  have cap := LowFaces.degree_bound sph g clear p
  let u := unique_edges D sph g six.1
  have small (i) (eq : (H).degree i = 5) : LowFaces.small D i :=
    (dual_degree D sph u i).symm.trans eq
  have take (i) (e : (H).Adj p i) (f : (H).degree i = 5) :
      i ∈ (LowFaces.lows D).neighborFinset p := by
    apply ((LowFaces.lows D).mem_neighborFinset _ _).mpr
    refine ⟨⟨e.ne,?_⟩,small p dp,small i f⟩
    obtain ⟨l,s,t⟩ := e
    exact ⟨l,fun h => h.1,s,t⟩
  let A : Finset (Face D) := {a,b,c,d}
  have sub : A ⊆ (LowFaces.lows D).neighborFinset p := by
    intro x h
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> apply take <;> assumption
  have four : A.card = 4 := by simp [A,ab,ac,ad,bc,bd,cd]
  have low := Finset.card_le_card sub
  rw [four,SimpleGraph.card_neighborFinset_eq_degree] at low
  exact (by decide : ¬(4 ≤ 3)) (low.trans (le_trans
    ((LowFaces.lows D).degree_instance_independent p _ _).le cap))

theorem fan_gain (state : Narrow G r U) {v : Face D}
    (high : 7 ≤ (H).degree v) (fan : Surround.Fan H v) (few : ¬Surround.Fork H v) :
    ∃ q, Better G r q := by
  apply gain_of_tait g state
  by_contra no
  let ok := geometry D sph (unique_edges D sph g six.1) g six
  exact few (fan_fork ok (covered D sph g six (wheel_fields D sph g all) no)
    (sparse D sph g six size all no) high fan)

end
end Sphere
end FourColor.Augment.Local.Straight
