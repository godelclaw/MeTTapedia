import MettapediaFourColor.LocalPortNecklace
import MettapediaFourColor.LocalPortFloodTieWheel

/-!
# The pentagonal pivot at any contact with a short petal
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
theorem pentagon_pivot {p v x : Face D} (five : (dual D sph).degree p = 5)
    (link : (dual D sph).Adj p v) (near : (dual D sph).Adj p x)
    (far : v ∉ Wheel.core (dual D sph) x)
    (small : ExceptBall (dual D sph) v 3 x) (pen : (dual D sph).degree x = 5) :
    TaitColorable G := by
  let u := unique_edges D sph g six.1
  let geo := geometry D sph u g six
  let R := turn D sph u
  let d : (dual D sph).Dart := ⟨(x,p),near.symm⟩
  let w (i : Index 0) := decide ((dual D sph).degree (petal R d i) = 5)
  have first : w 0 = true := decide_eq_true five
  obtain ⟨a,choice⟩ := touched_flags w first
  let e := WheelNeighborhood.around R d a.val
  have hub : e.fst = x := WheelNeighborhood.around_fst R d _
  have size : (dual D sph).degree e.fst = 0 + 5 := hub.symm ▸ pen
  have move (i : Index 0) : petal R e (-i) = petal R d (a + -i) := by
    have eq := Wheel.shift R geo.cyclic d (n := 0) pen (-a) i
    rw [neg_neg,neg_add,neg_neg,add_comm (-i)] at eq
    exact eq
  have meet : petal R e (-a) = p := by
    rw [move,add_neg_cancel]
    rfl
  have finish {k : ℕ} [NeZero k] {L : Layout 0 k}
      (ord : L.Ordered) (full : AllShort L) (width : ∀ i, L.width i = 1 ∨ L.width i = 2)
      (read : ReadsFlags L w a) : TaitColorable G := by
    have s (i : Index 0) : (dual D sph).degree (petal R e (-i)) = L.width i + 4 := by
      have flag := read i
      unfold w at flag
      rw [decide_eq_true_eq,← move] at flag
      have adj : (dual D sph).Adj x (petal R e (-i)) := hub ▸ petal_adjacent R e (-i)
      have lo : 5 ≤ (dual D sph).degree (petal R e (-i)) := geo.minimum_degree (petal R e (-i))
      have hi := (small.step adj).low (fun h => far (.inr (h ▸ adj)))
      rcases width i with m|m <;> omega
    have ext : v ∉ Wheel.core (dual D sph) e.fst := by rwa [hub]
    have cut : ExceptBall (dual D sph) v 3 e.fst := by rwa [hub]
    have short : L.width a = 1 := by
      have h := s a
      rw [meet,five] at h
      omega
    obtain ⟨t,hit⟩ := L.seen geo e size s ord a (by rwa [meet]) ext
    obtain ⟨A,test,pin⟩ := full a _ short ⟨t,rfl⟩
    obtain ⟨c,_⟩ := tie_wheel geo e size s ord (actual D sph u g geo) fields cut test pin hit
      (disk D sph u g geo L e size s ord).divides
    apply Moment.Chamber.colour (D := D) (q := fun i => PhysicalKempeBoundary.palette (c i)) sph g
    exact fun l j => c.valid (show (dual D sph).Adj (left D l) (outer D l) from
      ⟨l,rfl,rfl⟩) (PhysicalKempeBoundary.palette.injective j)
  rcases choice with h|h|h|h|h|h|h
  · exact finish arcEight_order all56665 (by decide +kernel) h
  · exact finish Rim56556.order all56556 (by decide +kernel) h
  · exact finish arcSix_order all55556 (by decide +kernel) h
  · exact finish Rim55555.order all55555 (by decide +kernel) h
  · exact finish Rim55566.order all55566 (by decide +kernel) h
  · exact finish Rim56666.order all56666 (by decide +kernel) h
  exact finish Rim56566.order all56566 (by decide +kernel) h

end Flood

end
end FourColor.Augment.Local.Port.Height
