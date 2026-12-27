import MettapediaFourColor.LocalPortFloodStraightWidth

/-!
# Colour a straight approach from a pentagon to a large face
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
theorem straight_paint {p x s v : Face D}
    (five : (dual D sph).degree p = 5) (lenx : (dual D sph).degree x = 6)
    (along : ∀ i, (dual D sph).Adj p i → (dual D sph).Adj x i → (dual D sph).degree i = 6)
    (l : Ray (dual D sph) v s x) (r : Ray (dual D sph) s x p)
    (small : ExceptBall (dual D sph) v 3 x) (len : (dual D sph).degree s = 6)
    (side : ∀ a, (dual D sph).Adj x a → (dual D sph).Adj s a → (dual D sph).degree a = 6) :
    TaitColorable G := by
  let H := dual D sph
  let u := unique_edges D sph g six.1
  let geo := geometry D sph u g six
  let d : H.Dart := ⟨(x,p),r.stem.symm⟩
  have size : H.degree d.fst = 1 + 5 := lenx
  have sizes := straight_width geo d size five along r len side
  have found := straight_hit geo d size sizes l r
  obtain ⟨col⟩ := east_exception geo d size sizes (actual D sph u g geo) fields small found
    (.inr (.inl rfl)) (disk D sph u g geo hex d size sizes hex_order).divides
  apply Moment.Chamber.colour (D := D) (q := fun i => PhysicalKempeBoundary.palette (col i)) sph g
  exact fun l w => col.valid (show H.Adj (left D l) (outer D l) from
    ⟨l,rfl,rfl⟩) (PhysicalKempeBoundary.palette.injective w)

include g six in
theorem separated_pentagon {p : Face D} (none : ¬LargePair (dual D sph) 5)
    (five : (dual D sph).degree p = 5) : TaitColorable G := by
  by_contra no
  let H := dual D sph
  let u := unique_edges D sph g six.1
  let geo := geometry D sph u g six
  obtain ⟨wide,iso⟩ := separated_belts D sph g six none no
  have fields := fields_from_geometry D sph g six (.inl (thin_of_no_pair none).uncrowded)
  have low (a : Face D) (h : H.degree a = 5) : SmallBall H 2 a :=
    Classical.byContradiction fun c => no (separated_near D sph g six none h c)
  apply no
  apply separated_one_spoke D sph g six none five (low _ five)
  intro x _ pet _ sun _
  obtain ⟨v,s,high,l,r⟩ := straight_of_light geo wide (low _ five) five pet sun
  obtain ⟨zone,belt⟩ := wide v high
  have small := (zone.step l.edge.symm).step l.stem.symm
  exfalso
  apply no
  apply straight_paint D sph g six fields five ((iso _ five).2 _ pet)
    (fun i h _ => (iso _ five).2 i h) l r small (belt.first _ l.edge.symm)
  intro a e f
  have mn : 5 ≤ H.degree a := geo.minimum_degree _
  have mx := (((low p five).step pet).step e).here
  have miss : H.degree a ≠ 5 := fun h =>
    Nat.not_lt_of_ge ((((low a h).step f.symm).step l.edge).here) high
  change H.degree a = 6
  omega

end Flood

end
end FourColor.Augment.Local.Port.Height
