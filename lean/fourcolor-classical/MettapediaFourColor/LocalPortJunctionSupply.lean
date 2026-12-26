import MettapediaFourColor.LocalPortJunctionGuard

/-!
# Supplying a repair before any global choice is made

The partial assignment, local lists and terminating arms are
tested on the original geometry. A single joint matching handles
all triangles. Independent choices of junction bits then work
on the surviving arms.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

variable {S A : Face D → Prop} {a c k : Face D → F2}

open Corners
variable {C : Tile (lows D) → Finset (Face D)} {pick : Tile (lows D) → Face D}

theorem subgraph (arms : Pruned (rest (dualGraph D) A) S) :
    Pruned (rest (dualGraph D) (added A pick)) S :=
  restrict_pruned (H := rest (dualGraph D) A) (K := rest (dualGraph D) (added A pick))
    (fun _ _ e => ⟨e.1,fun v => e.2.1 (.inl v),fun v => e.2.2 (.inl v)⟩) arms

include sphere g in
theorem guarded (five : CyclicallyFiveEdgeConnected G)
    (cl : LowFaces.Clear D) (h : Guard D A S a C) (lists : Corners.Supported C)
    (arms : Pruned (rest (dualGraph D) A) S) :
    ∃ pick c, Corners.Choice C pick ∧ whole D (paint (added A pick) a c) := by
  obtain ⟨pick,ok⟩ := choose_joint (sparse sphere g five cl) h.offers lists
  have fr := covered sphere g h ok
  obtain ⟨_,good⟩ := pruned (network sphere g five fr) (subgraph arms)
  obtain ⟨c,done,_⟩ := (criterion sphere g five fr).mpr good
  exact ⟨pick,c,ok,done⟩

include sphere g in
theorem supplied (internal : CubicDualInternallySixConnected G)
    (size : 20 ≤ Fintype.card V) (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (state : Narrow G r W) (h : Guard D A S a C) (lists : Corners.Supported C)
    (arms : Pruned (rest (dualGraph D) A) S) : ∃ r', Better G r r' := by
  apply gain_of_tait g state
  by_contra no
  have cl := clear_of_failure sphere g internal size all no
  obtain ⟨_,_,_,p⟩ := guarded sphere g internal.1 cl h lists arms
  exact no (Chamber.colour sphere g p)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
