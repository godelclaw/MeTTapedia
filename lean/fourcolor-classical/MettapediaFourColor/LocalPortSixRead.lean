import MettapediaFourColor.LocalPortSixColours
import MettapediaFourColor.LocalPortSixFives
import MettapediaFourColor.LocalPortSixSelection

/-!
# Reading a dual rim in primal order

Corner i in the primal enumeration sees neighbour −i in the
outward reading of the dual star. The corresponding change is
therefore at −i−1. This shift matters for the two flanks.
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

local instance readNeighbours {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sm : GraphBackedVertexMinimalTaitCounterexample D)
  {k : ℕ} [NeZero k] {z : Fin k → Face D} {x y h : Face D}

open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
open RimWord
local instance readFaces : Fintype (OrbitFace D.toRotationSystem) := Fintype.ofFinite _
local instance readEq : DecidableEq (OrbitFace D.toRotationSystem) := Classical.typeDecidableEq _


variable {r : Fin 6 → Face D} {d : Fin 6 → G.Dart}

def flip (i : Fin 6) := -(i + 1)

theorem read_order (row : RimAt (rotation D sm) h r) :
    ∃ d : Fin 6 → G.Dart, Cycle D h d ∧ ∀ i, outer D (d i) = r (-i) := by
  have corner (i : Fin 6) : ∃ e : G.Dart, left D e = h ∧ outer D e = r (-i) ∧
      outer D (advance D e) = r (-(i + 1)) := by
    have t := Wheel.Native.corner D sm (row.order (-(i + 1)))
    rw [(show ∀ j : Fin 6, -(j + 1) + 1 = -j by decide) i] at t
    exact t
  choose z q using corner
  have l (i) := (q i).1
  have o (i) := (q i).2.1
  refine ⟨z,⟨l,?_,?_,?_⟩,o⟩
  · intro i j e
    exact neg_injective (row.dist ((o i).symm.trans ((congrArg (outer D) e).trans (o j))))
  · intro m mem
    have site := (on_rim _).mp mem
    obtain ⟨i,u⟩ := row.covers (v := outer D m) ⟨m,site,rfl⟩
    refine ⟨-i,Crown.Native.simple D sm _ _ ((l _).trans site.symm) ?_⟩
    rw [o,neg_neg,u]
  intro i
  exact Crown.Native.simple D sm _ _ (((advance_left _).trans (l i)).trans (l _).symm)
    ((q i).2.2.trans (o _).symm)

theorem transfer (order : ∀ i, outer D (d i) = r (-i)) (p : Face D → Ink)
    {i j : Fin 6} (a : Six.PairAt (p ∘ r) i j) :
    Six.PairAt (word D d p) (flip i) (flip j) := by
  have change (x : Fin 6) :
      Six.change (word D d p) x = Six.change (p ∘ r) (flip x) := by
    simp only [Six.change,word,order,Function.comp_apply,flip]
    rw [(show ∀ i : Fin 6, -(i + 1) + 1 = -i by decide) x,add_comm]
  have rev : ∀ i j, flip i = j ↔ i = flip j := by decide
  intro x y
  rw [change,change,a,rev x i,rev x j,rev y i,rev y j]

theorem supply_split (row : RimAt (rotation D sm) h r) (c : Cycle D h d)
    (order : ∀ i, outer D (d i) = r (-i))
    {i j : Fin 6} {p : Face D → Ink} (hp : p ∈ exterior D sm h)
    (pat : Six.PairAt (p ∘ r) i j) :
    ∃ B M N, Clean.Split G B M N (Cycle.bases sm.toBridgelessSphericalCubicMapData
      (geometry_of_minimal D sm) c) (flip i) (flip j) := by
  have sphere := sm.toBridgelessSphericalCubicMapData
  have g := geometry_of_minimal D sm
  have cl : Closed (erase (graph D sm) (· = h)) (exterior D sm h) := (Stable.all _).closed
  have proper := cl.good p hp
  have ok : Vertex.Proper (disk D h) p := by
    rintro u v ⟨a,b,_,e,l,t⟩
    exact proper ⟨a,b,e,l,t⟩
  have full : Full (word D d p) := by
    have old := row.full (.all _) (fun q _ => impossible D sm q) trivial proper
    intro a
    obtain ⟨t,e⟩ := old a
    exact ⟨-t,by rw [word,order,neg_neg]; exact e⟩
  obtain ⟨l,u⟩ := Six.lone (fun i => ok (Cycle.side sphere c g i)) full
  obtain ⟨f,s,y,_⟩ := Cycle.mark_at sphere g c ok (i := l) rfl u
  have field := Cycle.pair_field sphere g c y (transfer D order p pat)
  exact Cycle.three_slices sphere g c (c.mem l) (Port.entry s) field

theorem supply_clean (row : RimAt (rotation D sm) h r) (c : Cycle D h d)
    (order : ∀ i, outer D (d i) = r (-i))
    {i j : Fin 6} {p : Face D → Ink} (hp : p ∈ exterior D sm h)
    (pat : Six.PairAt (p ∘ r) i j) :
    Clean.Supported G (Cycle.bases sm.toBridgelessSphericalCubicMapData
      (geometry_of_minimal D sm) c) (flip i) (flip j) := by
  obtain ⟨_,_,_,s⟩ := supply_split D sm row c order hp pat
  obtain ⟨m,e,_⟩ := s.current
  exact ⟨m,e⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Native.Sharp
