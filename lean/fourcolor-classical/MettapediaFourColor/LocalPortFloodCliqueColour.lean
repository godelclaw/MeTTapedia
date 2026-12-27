import MettapediaFourColor.LocalPortFloodCliqueWheel

/-!
# Two nonadjacent contacts are necessary around each hexagonal neighbour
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
theorem clique_colour {n k : ℕ} [NeZero k] {L : Layout n k} {A : Set (Fin k)}
    (d : (dual D sph).Dart) (small : SmallBall (dual D sph) 2 d.fst)
    (close : ¬SpreadSites (dual D sph) d.fst)
    (hd : (dual D sph).degree d.fst = n + 5)
    (shape : ∀ i : Index n, (dual D sph).degree (petal (turn D sph uniq) d (-i)) = L.width i + 4)
    (ord : L.Ordered) (long : 4 ≤ k) (t : OptionAt L A) (mirror : Flip L)
    (gap : DisjointGaps A (flipSet A)) : TaitColorable G := by
  let geo := geometry D sph uniq g six
  obtain ⟨col⟩ := clique_wheel geo d hd shape ord (actual D sph uniq g geo)
    fields small close long t mirror gap (disk D sph uniq g geo L d hd shape ord).divides
  apply Moment.Chamber.colour (D := D) (q := fun i => PhysicalKempeBoundary.palette (col i)) sph g
  exact fun l w => col.valid (show (dual D sph).Adj (left D l) (outer D l) from
    ⟨l,rfl,rfl⟩) (PhysicalKempeBoundary.palette.injective w)

include g six fields in
theorem clique_isolated {p : Face D} (h : Isolated (dual D sph) p)
    {x} (near : (dual D sph).Adj p x) (close : ¬SpreadSites (dual D sph) x)
    (centre : SmallBall (dual D sph) 3 p) : TaitColorable G := by
  by_cases e : Paired (dual D sph) p
  · exact distant_pair D sph g six (.inr fields) centre h e
  have small := centre.step near
  let u := unique_edges D sph g six.1
  let geo := geometry D sph u g six
  let d : (dual D sph).Dart := ⟨(x,p),near.symm⟩
  let y (i : Index 1) := petal (turn D sph u) d (-i)
  have size : (dual D sph).degree d.fst = 1 + 5 := h.2 _ near
  have zero : (dual D sph).degree (y 0) = 5 := h.1
  have away (i : Index 1) (f : (dual D sph).degree (y i) ≠ 5) :
      (dual D sph).degree (y i) = 6 := by
    have low : 5 ≤ (dual D sph).degree (y i) := geo.minimum_degree (y i)
    have hi : (dual D sph).degree (y i) ≤ 6 :=
      (small.step (petal_adjacent (turn D sph u) d (-i))).here
    omega
  have other (i : Index 1) (n : i ≠ 0) (m : i ≠ 3) : (dual D sph).degree (y i) = 6 :=
    away i (fun s => (only_opposite geo d size h e (i := i) s).elim n m)
  by_cases opposite : (dual D sph).degree (y 3) = 5
  · refine clique_colour D sph u g six fields d small close size ?_
      Partition.Rim566566.order (by decide)
      (A := splitEnds) ⟨split_test,split_pins,split_flanks,split_strategy⟩ ?_ ?_
    · intro i
      fin_cases i
      · exact zero
      · exact other 1 (by decide) (by decide)
      · exact other 2 (by decide) (by decide)
      · exact opposite
      · exact other 4 (by decide) (by decide)
      exact other 5 (by decide) (by decide)
    · unfold Flip Layout.Joined
      decide +kernel
    · unfold DisjointGaps Near
      simp only [flipSet,Set.mem_ofPred_eq,splitEnds]
      decide +kernel
  refine clique_colour D sph u g six fields d small close size ?_ hex_order (by decide)
    (A := east) ⟨east_test,?_,?_,hex_east⟩ ?_ ?_
  · intro i
    fin_cases i
    · exact zero
    · exact other 1 (by decide) (by decide)
    · exact other 2 (by decide) (by decide)
    · exact away 3 opposite
    · exact other 4 (by decide) (by decide)
    exact other 5 (by decide) (by decide)
  · unfold Twin Layout.Joined
    simp only [east,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Flanks Near
    simp only [east,Set.mem_ofPred_eq]
    decide +kernel
  · unfold Flip Layout.Joined
    decide +kernel
  unfold DisjointGaps Near
  simp only [flipSet,Set.mem_ofPred_eq,east]
  decide +kernel

end Flood

end
end FourColor.Augment.Local.Port.Height
