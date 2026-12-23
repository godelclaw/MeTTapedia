import MettapediaFourColor.LocalPortSevenPin
import MettapediaFourColor.LocalPortBridgeNative

/-!
# Mobile entrances on actual seven-sided faces

For each adjacent pair of positions contract the centre with
alternate neighbours away from that pair. This chooses a single
colouring which serves the first slide and the subsequent tour.
The starting colouring can depend on the pair.
-/
namespace FourColor.Augment.Local.Port.Dual.Cycle.Native
open Moment Seven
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

local instance pinNeighbours {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sm : GraphBackedVertexMinimalTaitCounterexample D)
  {u : Face D} {d : Seven.I → G.Dart}

theorem backwards (c : Cycle D u d) :
    RimAt (rotation D sm) u (fun i => outer D (d (-i))) where
  dist := by
    intro i j e
    exact neg_injective (c.inj (Crown.Native.simple D sm _ _
      ((c.mem _).trans (c.mem _).symm) e))
  covers := by
    rintro v ⟨m,l,r⟩
    obtain ⟨i,rfl⟩ := c.onto m ((on_rim _).mpr l)
    exact ⟨-i,by rw [neg_neg]; exact r⟩
  order := by
    intro i
    have e := read_corner D sm (d (-(i+1)))
    rw [c.mem,c.next,show -(i+1)+1 = -i by abel] at e
    exact e

theorem choose (c : Cycle D u d) (small : Region.Supply (graph D sm)) :
    mobile D u (d 0) ∨ mobile D u (d 6) := by
  let z := fun i : I => outer D (d i)
  let S : Set (Face D) := {v | ∃ i : I, i.val % 2 = 1 ∧ v = z i}
  have row := backwards D sm c
  have near : ∀ i ∈ S, (graph D sm).Adj u i := by
    rintro _ ⟨i,_,rfl⟩
    exact ⟨d i,c.mem _,rfl⟩
  have apart : ∀ i ∈ S, ∀ j ∈ S, ¬(graph D sm).Adj i j := by
    rintro _ ⟨i,a,rfl⟩ _ ⟨l,b,rfl⟩
    have ne : ∀ i l : I, i.val % 2 = 1 → l.val % 2 = 1 → -i+1 ≠ -l := by decide
    simpa only [neg_neg] using row.no_chord (geometry D sm) (-i) (-l) (ne _ _ a b) (ne _ _ b a)
  have anchor : (graph D sm).Adj u (z 0) := ⟨d 0,c.mem _,rfl⟩
  have off : z 0 ∉ S := by
    rintro ⟨i,z',v⟩
    have e : (0 : I) = i := c.inj (Crown.Native.simple D sm _ _
      ((c.mem 0).trans (c.mem i).symm) v)
    rw [← e] at z'
    contradiction
  obtain ⟨p,ok,eq⟩ := PlanarCuts.Bridge.pin (geometry D sm)
    (EvenWheelExteriorConnected.ambient_connected D sm) small near apart
    (j := z 1) ⟨1,rfl,rfl⟩ anchor off
  have prop : Vertex.Proper (disk D u) p := by
    rintro _ _ ⟨a,b,_,m,rfl,rfl⟩
    exact ok ⟨a,b,m,rfl,rfl⟩
  exact mobile_of_pin sm.toBridgelessSphericalCubicMapData (geometry_of_minimal D sm)
    c prop (eq _ ⟨3,rfl,rfl⟩) (eq _ ⟨5,rfl,rfl⟩)

theorem cover (c : Cycle D u d) (small : Region.Supply (graph D sm)) (i : I) :
    mobile D u (d i) ∨ mobile D u (d (i+1)) := by
  have h := choose D sm (reroot c (i+1)) small
  rw [add_zero,show i+1+6 = i by rw [add_assoc,show (1 : I)+6 = 0 by decide,add_zero]] at h
  exact h.symm

end
end FourColor.Augment.Local.Port.Dual.Cycle.Native

namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence ReferenceEvenWheelExclusion
open MinimalExceptionalEmbedding (rotation)
open EvenWheelBoundaryReading (Index petal)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
local instance mobileEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance mobileAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance mobileN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance mobileF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _
open FourColor.Augment.Local.Port.Dual

theorem mobile_entry {u : Face (original A small pt)}
    {d : Seven.I → _}
    (c : Cycle (original A small pt) u d) (i : Seven.I) :
    Cycle.mobile (original A small pt) u (d i) ∨ Cycle.mobile (original A small pt) u (d (i+1)) :=
  Cycle.Native.cover (original A small pt) (native A small pt) c (Region.supply A small pt) i

end
end FourColor.Augment.Local.Port.Wheel
