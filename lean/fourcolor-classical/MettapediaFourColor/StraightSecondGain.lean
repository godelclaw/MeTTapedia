import MettapediaFourColor.StraightSecondPair
import MettapediaFourColor.LocalPortFloodClusteredGain
import MettapediaFourColor.LocalPortFloodDivide

/-!
# A pair of large faces within three steps near every pentagon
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


open Surround Port.Wheel
variable {r : V → F2} {U : Finset V}
  (six : CubicDualInternallySixConnected G)
include g six

theorem covered (fields : WheelFields H) (no : ¬TaitColorable G) : Surround.Covered H := by
  intro x y five e dy
  by_contra! h
  exact no (near_tait D sph g six e.symm dy five (fun z hz => Nat.le_of_lt_succ (h z hz)) fields)

theorem second_obstruction (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (initial : Residual G (FourColor.Augment.Local.around D) r U)
    (no : ¬∃ q, Better G r q) :
    Surround.Covered H ∧ ∀ x, (H).degree x = 5 →
      Close H x ∧ (¬Touch H x → ∀ a b, ∃ z, Two H x z ∧ z ≠ a ∧ z ≠ b) := by
  have cov := covered D sph g six (wheel_fields D sph g all)
    (fun col => no (gain_of_tait g initial.narrow col))
  let ok := geometry D sph (unique_edges D sph g six.1) g six
  exact ⟨cov,fun _ five => ⟨Surround.close ok cov five,third ok cov five⟩⟩

/-- Pairwise distance at least four suffices, without any given colouring. -/
theorem separated_four (none : ¬LargePair H 3) : TaitColorable G := by
  by_cases pair : TwoLarge D sph
  · obtain ⟨v,_,_,high,_⟩ := pair
    have pos := enough_fives D sph g six v high
    obtain ⟨p,h⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) pos)
    have thin : Thin H := by
      intro X n big
      obtain ⟨u,m⟩ := n
      refine ⟨u,m,?_⟩
      rintro i j ⟨a,w,l,d,e⟩ _
      exact (none ⟨u,w,d.symm,big _ m,big _ l,.cons a (.cons e .nil),by simp⟩).elim
    by_contra bad
    have fields := fields_from_geometry D sph g six (.inl thin.uncrowded)
    let ok := geometry D sph (unique_edges D sph g six.1) g six
    obtain ⟨a,b,s,t,d,w⟩ := Surround.close ok (covered D sph g six fields bad)
      (x := p) (Finset.mem_filter.mp h).2
    exact none ⟨a,b,d,s.1,t.1,w⟩
  exact at_most_one_large D sph g six pair

end
end Sphere
end FourColor.Augment.Local.Straight
