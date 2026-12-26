import MettapediaFourColor.LocalPortSixRead
import MettapediaFourColor.LocalPortSixCommon

/-!
# Four forced exchanges at one hexagon

Each of the four positions supplies both input matchings. In a
least counterexample every choice, even an alternative to the
supplied diameter, must create a mixed odd circuit. No two such
inputs can share a disjoint pairing of the exterior.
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

local instance forkNeighbours {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sm : GraphBackedVertexMinimalTaitCounterexample D)
  {k : ℕ} [NeZero k] {z : Fin k → Face D} {x y h : Face D}

open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
open RimWord
local instance forkFaces : Fintype (OrbitFace D.toRotationSystem) := Fintype.ofFinite _
local instance forkEq : DecidableEq (OrbitFace D.toRotationSystem) := Classical.typeDecidableEq _


open GoertzelV24SimpleGraphTaitBridge
open Phase.Region.Splice Phase.Region.Splice.Barrier

variable {r : Fin 6 → Face D} (row : RimAt (rotation D sm) h r)

def FourForks (G : SimpleGraph V) (w : Fin 6 ↪ V) : Prop :=
  (∀ i, Clean.Supported G w i (i + 3)) ∧
  ∀ j : Fin 6, j ≠ 1 → j ≠ 4 → Clean.Supported G w j (j + 2) ∧
    ∀ (i : Fin 6) (M N : SimpleGraph V), i ≠ j → i ≠ j + 1 → i ≠ j + 2 →
      Clean G M w i (j + 1) → Clean G N w j (j + 2) →
      Clean.Mixed G M N w (w i) ∧
      ∀ B, OutsidePair G B (rimSet w) →
        (∀ ⦃x y⦄, B.Adj x y → ¬M.Adj x y) → ¬(∀ ⦃x y⦄, B.Adj x y → ¬N.Adj x y)

include row in
theorem four_forks (a : (graph D sm).degree (r 0) = 5) (b : (graph D sm).degree (r 1) = 5) :
    ∃ (d : Fin 6 → G.Dart) (c : Cycle D h d), (∀ i, outer D (d i) = r (-i)) ∧
      FourForks G (Cycle.bases sm.toBridgelessSphericalCubicMapData
        (geometry_of_minimal D sm) c) := by
  obtain ⟨d,c,order⟩ := read_order D sm row
  obtain ⟨_,_,opp,rect⟩ := inputs D sm row a b
  refine ⟨d,c,order,?_,?_⟩
  · intro j
    obtain ⟨p,hp,e⟩ := opp (flip j)
    have m := supply_clean D sm row c order hp e
    rwa [(show ∀ x, flip (flip x) = x by decide) j,
      (show ∀ x, flip (flip x + 3) = x + 3 by decide) j] at m
  intro j u v
  constructor
  · obtain ⟨k,off,x,y,s⟩ := (show ∀ t : Fin 6, t ≠ 1 → t ≠ 4 →
        ∃ k : Fin 3, k ≠ 1 ∧ ∃ x y,
          (flip (Six.left k x) = t ∧ flip (Six.right k y) = t + 2) ∨
          (flip (Six.left k x) = t + 2 ∧ flip (Six.right k y) = t) by decide) j u v
    obtain ⟨p,hp,e⟩ := rect k off x y
    obtain ⟨M,m⟩ := supply_clean D sm row c order hp e
    refine ⟨M,?_⟩
    rcases s with ⟨q,t⟩|⟨q,t⟩
    · rwa [q,t] at m
    rw [q,t] at m
    exact m.rev
  intro i M N x y z m n
  have g := geometry_of_minimal D sm
  have side := Cycle.boundary sm.toBridgelessSphericalCubicMapData g c
  have no := graphBackedVertexMinimalTaitCounterexample_not_graphTaitColorable D sm
  exact ⟨(Clean.fork_colour g side m n ⟨x,y,z⟩).resolve_left no,
    fun _ s one two => no (Clean.shared g side m n ⟨x,y,z⟩ s one two)⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Native.Sharp
