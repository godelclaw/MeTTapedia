import MettapediaFourColor.LocalPortSixForced
import MettapediaFourColor.LocalPortSixRoutes

/-!
# Two different exterior pairings forced by the pentagons

The two rectangles share one diameter as a boundary request.
They cannot use the same exterior pairing. The theorem does not
identify the two witnesses of that request.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Native.Sharp
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open MinimalExceptionalEmbedding (graph rotation)
open FourColor.Augment.Local.Port.Wheel.Native ExceptionalCoreOrientation

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance twinNeighbours {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sm : GraphBackedVertexMinimalTaitCounterexample D)
  {k : ℕ} [NeZero k] {z : Fin k → Face D} {x y h : Face D}

open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
open RimWord
local instance twinFaces : Fintype (OrbitFace D.toRotationSystem) := Fintype.ofFinite _
local instance twinEq : DecidableEq (OrbitFace D.toRotationSystem) := Classical.typeDecidableEq _


open GoertzelV24SimpleGraphTaitBridge
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {r : Fin 6 → Face D} {d : Fin 6 → G.Dart} (row : RimAt (rotation D sm) h r)

def Box (G B : SimpleGraph V) (w : Fin 6 ↪ V) (i : Fin 6) : Prop :=
  OutsidePair G B (rimSet w) ∧ Clean.Hosts G B w i (i + 2) ∧
  Clean.Hosts G B w (i + 5) (i + 2) ∧ Clean.Hosts G B w i (i + 3) ∧
  Clean.Hosts G B w (i + 5) (i + 3)

omit [DecidableRel G.Adj] in
theorem Box.common {B : SimpleGraph V} {w : Fin 6 ↪ V}
    (b : Box G B w 0 ∨ Box G B w 2) : Clean.Hosts G B w 2 5 := by
  rcases b with b|b
  · obtain ⟨m,c,t⟩ := b.2.2.1
    exact ⟨m,c.rev,t⟩
  exact b.2.2.2.1

theorem separate {B C : SimpleGraph V} {w : Fin 6 ↪ V} (g : Geometry G)
    (side : ∀ t, G.Adj (w t) (w (t + 1))) (no : ¬TaitColorable G)
    (b : Box G B w 0) (c : Box G C w 2) :
    B ≠ C ∧ ¬ Clean.Hosts G B w 1 5 ∧ ¬ Clean.Hosts G C w 0 2 := by
  have cut (F : SimpleGraph V) (p : OutsidePair G F (rimSet w))
      (s : Clean.Hosts G F w 0 2) (t : Clean.Hosts G F w 1 5) : False := by
    obtain ⟨_,m,a⟩ := s
    obtain ⟨_,n,z⟩ := t
    exact no (Clean.shared (j := 0) (i := 5) g side n.rev m (by decide) p z a)
  have both : Clean.Hosts G C w 1 5 := c.2.2.2.2
  exact ⟨fun eq => cut B b.1 b.2.1 (eq.symm ▸ both),cut B b.1 b.2.1,
    fun x => cut C c.1 x both⟩

include row in
theorem boxes (a : (graph D sm).degree (r 0) = 5) (b : (graph D sm).degree (r 1) = 5)
    (c : Cycle D h d) (order : ∀ i, outer D (d i) = r (-i)) :
    let w := Cycle.bases sm.toBridgelessSphericalCubicMapData (geometry_of_minimal D sm) c
    ∃ B C, Box G B w 0 ∧ Box G C w 2 ∧ B ≠ C ∧
      Clean.Hosts G B w 2 5 ∧ Clean.Hosts G C w 2 5 ∧
      ¬ Clean.Hosts G B w 1 5 ∧ ¬ Clean.Hosts G C w 0 2 := by
  have g := geometry_of_minimal D sm
  let w := Cycle.bases sm.toBridgelessSphericalCubicMapData g c
  have side := Cycle.boundary sm.toBridgelessSphericalCubicMapData g c
  have no := graphBackedVertexMinimalTaitCounterexample_not_graphTaitColorable D sm
  obtain ⟨_,_,_,rect⟩ := inputs D sm row a b
  have at_slot (j : Fin 6) (known : j = 0 ∨ j = 2) : ∃ B, Box G B w j := by
    obtain ⟨k,off,x,y,s⟩ := (show ∀ t : Fin 6, t = 0 ∨ t = 2 →
        ∃ k : Fin 3, k ≠ 1 ∧ ∃ x y,
          (flip (Six.left k x) = t ∧ flip (Six.right k y) = t + 2) ∨
          (flip (Six.left k x) = t + 2 ∧ flip (Six.right k y) = t) by decide) j known
    obtain ⟨p,hp,e⟩ := rect k off x y
    have slots : ∃ B M N, Clean.Split G B M N w j (j + 2) := by
      rcases s with ⟨q,t⟩|⟨q,t⟩
      · rw [← t,← q]
        exact supply_split D sm row c order hp e
      have rev : Six.PairAt (p ∘ r) (Six.right k y) (Six.left k x) := by
        simpa only [Six.PairAt,or_comm] using e
      rw [← q,← t]
      exact supply_split D sm row c order hp rev
    obtain ⟨B,M,N,v⟩ := slots
    obtain ⟨_,_,x,y,z⟩ := v.bracket g side no
    exact ⟨B,v.third,v.current,x,y,z⟩
  obtain ⟨B,bx⟩ := at_slot 0 (.inl rfl)
  obtain ⟨C,cx⟩ := at_slot 2 (.inr rfl)
  obtain ⟨ne,u,v⟩ := separate g side no bx cx
  exact ⟨B,C,bx,cx,ne,Box.common (.inl bx),Box.common (.inr cx),u,v⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Native.Sharp
