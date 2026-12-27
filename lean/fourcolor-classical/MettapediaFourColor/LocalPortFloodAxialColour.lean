import MettapediaFourColor.LocalPortFloodAxialProfile

/-!
# Colouring from two pentagons in the same direction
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
theorem axial_colour_at {v s x p a : Face D}
    (high : 7 ≤ (dual D sph).degree v) (ball : ExceptBall (dual D sph) v 5 v)
    (l : Ray (dual D sph) v s x) (r : Ray (dual D sph) s x p)
    (size_p : (dual D sph).degree p = 5)
    (side : ∀ i, (dual D sph).Adj x i → (dual D sph).Adj p i → (dual D sph).degree i = 6)
    (five : (dual D sph).degree a = 5)
    (e : (dual D sph).Adj x a) (f : (dual D sph).Adj s a) : TaitColorable G := by
  by_contra no
  let H := dual D sph
  let u := unique_edges D sph g six.1
  let geo := geometry D sph u g six
  let d : H.Dart := ⟨(x,p),r.stem.symm⟩
  have b := belt D sph g six fields ball no
  have size : H.degree d.fst = 1 + 5 := b.single x s l.stem l.edge l.far l.one
  have small := (ball.step l.edge.symm).step l.stem.symm
  have link := read_hex geo d size
  obtain ⟨k,inst,L,A,ord,test,play,w⟩ :=
    Ray.profile_at geo l r b small size_p side five e f link
  have ray : Ray H v (petal (turn D sph u) d (- (3 : Index 1))) d.fst := by
    have eq : s = petal (turn D sph u) d (- (3 : Index 1)) :=
      r.reverse.opposite (z := fun i => petal (turn D sph u) d (-i)) link
    rw [←eq]
    exact l
  obtain ⟨col⟩ := axial_wheel geo d size w ord (actual D sph u g geo) fields small high
    ray test play (disk D sph u g geo L d size w ord).divides
  apply no
  apply Moment.Chamber.colour (D := D) (q := fun i => PhysicalKempeBoundary.palette (col i)) sph g
  exact fun l w => col.valid (show H.Adj (left D l) (outer D l) from
    ⟨l,rfl,rfl⟩) (PhysicalKempeBoundary.palette.injective w)

include g six fields in
theorem axial_colour {v s x p a : Face D}
    (high : 7 ≤ (dual D sph).degree v) (ball : ExceptBall (dual D sph) v 5 v)
    (l : Ray (dual D sph) v s x) (r : Ray (dual D sph) s x p)
    (iso : Isolated (dual D sph) p) (five : (dual D sph).degree a = 5)
    (e : (dual D sph).Adj x a) (f : (dual D sph).Adj s a) : TaitColorable G :=
  axial_colour_at D sph g six fields high ball l r iso.1 (fun i _ => iso.2 i) five e f

include g six in
theorem paired_direction_colour {v s : Face D}
    (none : ¬LargePair (dual D sph) 5) (high : 7 ≤ (dual D sph).degree v)
    (pair : PairedDirection (dual D sph) v s) : TaitColorable G := by
  by_contra no
  obtain ⟨x,p,a,l,r,m,n,e,f⟩ := pair
  have zone (i) (t : 7 ≤ (dual D sph).degree i) : ExceptBall (dual D sph) i 5 i := by
    by_contra miss
    obtain ⟨w,d,k,t',u⟩ := not_except_iff.mp miss
    exact none ⟨i,w,d.symm,t,k,t',u⟩
  have fields := fields_from_geometry D sph g six (.inl (thin_of_no_pair none).uncrowded)
  have iso := rays_isolated D sph g six fields m (fun i t _ => zone i t) no
  exact no (axial_colour D sph g six fields high (zone v high) l r iso n e f)

end Flood

end
end FourColor.Augment.Local.Port.Height
