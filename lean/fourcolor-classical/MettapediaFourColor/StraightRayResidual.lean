import MettapediaFourColor.StraightRayGain
import MettapediaFourColor.StraightRelayResidual

/-! # Necessary junction and relay counts on the same dual graph -/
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

open Surround
open Pentads Curvature

def RayPressure {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [H.LocallyFinite] :=
  let s := Fives H
  24 + Ray.excess H s ≤ Ray.deficit H s ∧
  12 ≤ (Ray.stalled H s).card + (Ray.twos H s).card ∧ 12 ≤ (Ray.missed H s).card

theorem ray_pressure {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
    (g : Geometry G) (six : CubicDualInternallySixConnected G)
    (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {r : V → F2} {U : Finset V} (state : Narrow G r U) (fail : ¬∃ q, Better G r q) :
    RayPressure (dual D sph) := by
  let H := dual D sph
  let a := geometry D sph (unique_edges D sph g six.1) g six
  let s := Fives H
  have b : s ⊆ Fives H := Finset.Subset.refl _
  have j : Ray.Closed H s := by
    intro q h _ _ no
    have := a.minimum_degree h
    have e : H.degree h ≠ 5 := fun k => no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩)
    change 5 ≤ H.degree h at this
    omega
  have z : OpenNear D sph s := ray_open D sph g all
  have stop : ¬ TaitColorable G := fun t => fail (gain_of_tait g state t)
  have clear := ray_clear D sph g six b z stop
  have u : 24 + Ray.excess H s ≤ Ray.deficit H s :=
    le_of_not_gt fun low => fail (ray_gain D sph g six b all state low)
  have v := Ray.charge a b j clear
  have w := Ray.bound a b j clear
  rw [Finset.sdiff_self, Finset.card_empty, zero_add] at v
  have cap (d e t : ℕ) (l : 24 + e ≤ d) (r : d ≤ 2 * t) : 12 ≤ t := by omega
  exact ⟨u,cap _ _ _ u v,cap _ _ _ u w⟩

theorem persist_of_junction (solve :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
      (six : CubicDualInternallySixConnected G), 20 ≤ Fintype.card V → ∀ g : Geometry G,
      (∀ i j, G.Adj i j → ∃ f, Single G i j f) →
      ContourSupply (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) →
      LockedMarks D sph → LockedTriples D sph → Persistent D sph →
      (let H := dual D sph
       120 + Relay.reserve H ≤ Relay.burden H + 4 * Relay.partners H ∧
       Relay.burden H ≤ 14 * (Relay.sites H).card) →
      RayPressure (dual D sph) →
      ∀ r U, Residual G (FourColor.Augment.Local.around D) r U → ∃ q, Better G r q) :
    PersistRemaining := by
  apply persist_of_relay
  intro V _ _ G _ D sph six size g all supply one three joint relay r U state
  by_contra fail
  exact fail (solve G D sph six size g all supply one three joint relay
    (ray_pressure D sph g six all state.narrow fail) r U state)
end
end Sphere
end FourColor.Augment.Local.Straight
