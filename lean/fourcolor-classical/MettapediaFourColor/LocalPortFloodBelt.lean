import MettapediaFourColor.LocalPortFloodTwoHexagons

/-!
# What a single large face forces in its first two layers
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


/-- The subgraph with two distinct paths of length two between non-neighbours. -/
def SharedSite {W : Type} (H : SimpleGraph W) (v x : W) :=
  v ∉ Wheel.core H x ∧ ∃ s y, s ≠ y ∧
    H.Adj x s ∧ H.Adj x y ∧ H.Adj s v ∧ H.Adj y v

/-- All neighbours are hexagons. So are the sites reached by just one
two-step path. A site reached by two has only hexagonal neighbours. -/
structure Belt {W : Type} (H : SimpleGraph W) [H.LocallyFinite] (v : W) : Prop where
  first : ∀ s, H.Adj v s → H.degree s = 6
  single : ∀ p s, H.Adj p s → H.Adj s v → v ∉ Wheel.core H p →
    (∀ y, H.Adj p y → H.Adj v y → y = s) → H.degree p = 6
  beyond : ∀ x, SharedSite H v x → ∀ p, H.Adj x p → H.degree p = 6

include g six fields in
theorem belt {v : Face D} (ball : ExceptBall (dual D sph) v 5 v)
    (no : ¬TaitColorable G) : Belt (dual D sph) v := by
  let H := dual D sph
  let geo := geometry D sph (unique_edges D sph g six.1) g six
  have hex (p) (hi : H.degree p ≤ 6) (restore : H.degree p = 5 → TaitColorable G) :
      H.degree p = 6 := by
    have low : 5 ≤ H.degree p := geo.minimum_degree p
    have miss : H.degree p ≠ 5 := fun h => no (restore h)
    omega
  have first (s) (e : H.Adj v s) : H.degree s = 6 :=
    hex _ ((ball.step e).low e.ne.symm) fun h =>
      isolated_contact D sph g six fields h e.symm ball
  have beyond (x) (m : SharedSite H v x) (p) (e : H.Adj x p) : H.degree p = 6 := by
    obtain ⟨far,s,y,d,a,b,l,r⟩ := m
    have z := (ball.step l.symm).step a.symm
    apply hex _ ((z.step e).low (fun h => far (.inr (h ▸ e))))
    intro size
    exact two_hexagons D sph g six fields size e a b d (first _ l.symm) (first _ r.symm)
      l r far z
  refine ⟨first,?_,beyond⟩
  intro p s a e far only
  obtain ⟨x,y,c,d,off,l⟩ := opposite_side geo (first s e.symm) a.symm e far only
  have xy : H.Adj x y := d.1
  have ys : H.Adj y s := (Corner.rotate (turn D sph _) geo.triangular d).1
  exact beyond x ⟨off,s,y,ys.ne.symm,c.1,xy,e,l⟩ p c.2.1

end Flood

end
end FourColor.Augment.Local.Port.Height
