import MettapediaFourColor.LocalPortTripleGain
import MettapediaFourColor.LocalPortMomentNative

/-!
# Consequences in the native spherical dual

Every required disk follows from the rotation. At a seven with
five-neighbour runs of three and two, the two runs are separated
even when passages across paired sixes are allowed.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Native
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

local instance atlasNeighbours {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sm : GraphBackedVertexMinimalTaitCounterexample D)
  {k : ℕ} [NeZero k] {z : Fin k → Face D} {x y h : Face D}


open EvenWheelBoundaryReading
open GoertzelV24OrbitFaceCyclicOrder
local instance tripleFaces : Fintype (OrbitFace D.toRotationSystem) := Fintype.ofFinite _
local instance tripleEq : DecidableEq (OrbitFace D.toRotationSystem) := Classical.typeDecidableEq _

theorem atlas : Triple.Atlas (rotation D sm) where
  geo := geometry D sm
  five := fun c => rim_disk D sm c (by decide +kernel)
  six := fun c => rim_disk D sm c (by decide +kernel)
  triangle := fun c => triangle_disk D sm c
  seven := fun c => triple_disk D sm c

variable {S B : Face D → Prop} {e : (graph D sm).Dart}

theorem network_gain {A : Finset (graph D sm).Dart}
    (net : Triple.Returns (rotation D sm) S A) (source : e ∈ A)
    {s : V → F2} {U : Finset V} (state : Narrow G s U) : ∃ t, Better G s t :=
  Triple.gain sm.toBridgelessSphericalCubicMapData (H := graph D sm) (fun _ _ => Iff.rfl)
    (geometry_of_minimal D sm) (fun _ _ a => single_of_minimal D sm a) (atlas D sm) state net source

theorem terminal (S : Face D → Prop) (source : B e.snd) :
    ∃ a : (graph D sm).Dart, B a.snd ∧ ¬Triple.Sends (rotation D sm) S B a.snd := by
  obtain ⟨_,start⟩ := supply D sm e.adj
  rcases Triple.select (e := e) (S := S) (atlas D sm) source start with ⟨p,_,ok⟩|⟨a,b,c,_⟩
  · exact (impossible D sm p ok).elim
  exact ⟨a,b,c⟩

theorem separated (d : (graph D sm).Dart) (deg : (graph D sm).degree d.fst = 7)
    (run : ∀ i : Fin 7, i.val < 3 ∨ i = 4 ∨ i = 5 →
      (graph D sm).degree (petal (n := 2) (rotation D sm) d i) = 5) :
    ¬Relation.ReflTransGen (Triple.Passage (rotation D sm)
      (fun v => v = d.fst ∨ (graph D sm).degree v ≤ 6))
      (petal (n := 2) (rotation D sm) d 4) (petal (n := 2) (rotation D sm) d 1) := by
  intro back
  have row := Triple.read_row (geometry D sm) d deg (fun i a => run i (.inl a))
  have thin (i : Fin 7) (a : i.val < 3 ∨ i = 4 ∨ i = 5) :
      Triple.Thin (graph D sm) (fun v => v = d.fst ∨ (graph D sm).degree v ≤ 6)
        (petal (n := 2) (rotation D sm) d i) :=
    ⟨.inr (by rw [run i a]; decide),run i a⟩
  obtain ⟨_,start⟩ := supply D sm (row.wheel.spoke 1)
  obtain ⟨p,_,ok⟩ := Triple.linked (atlas D sm) row (.inl rfl)
    (fun i a => (thin i (.inl a)).free) (thin 1 (by decide)) (thin 4 (by decide))
    (thin 5 (by decide)) back start
  exact impossible D sm p ok

end
end FourColor.Augment.Local.Port.Dual.Moment.Native
