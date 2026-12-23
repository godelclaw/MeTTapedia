import MettapediaFourColor.LocalPortEntrance

/-!
# Native selection and a common trajectory

Each counted entrance is a real pentagon with a legal start and a
specified passage through a short contact to a large face. Independently,
every valid start anywhere can reach some large face. This second
statement supplies neither a chosen destination nor a degree bound.
-/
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
local instance viaRefEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance viaRefAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance viaRefN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance viaRefF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _
open FourColor.Augment.Local.Port.Dual GoertzelV24SimpleGraphTaitBridge

def passage (x : Face (original A small pt)) :=
  let D := original A small pt
  ShortFaces.Good D.toRotationSystem x ∧
  ∃ d n, left D d = x ∧ Port.Dual.Short D (outer D d) ∧ left D n = x ∧
    7 ≤ (rim D (outer D n)).card ∧ (rim D (outer D n)).card ≤ 13 ∧
    Budget.score (dualGraph A small pt) (outer D n) ≤ 11 ∧
    (∃ z, Valid z ∧ Reached D z x) ∧
    ∀ z, Valid z → Reached D z x → Via D z d n

theorem entry_passage {x : Face (original A small pt)}
    (h : x ∈ Budget.entries (dualGraph A small pt)) : passage A small pt x := by
  let D := original A small pt
  let sm := native A small pt
  have good := entry_good A small pt h
  obtain ⟨d,l,r⟩ := short_dart good
  obtain ⟨n,e,b,t,c⟩ := entry_exit A small pt h
  refine ⟨good,d,n,l,r,e,b,t,c,?_,?_⟩
  · obtain ⟨f,s⟩ := single_of_minimal D sm d.adj
    exact ⟨(d,f),entry s,d,l,f,.refl⟩
  intro z a w
  exact via sm.toBridgelessSphericalCubicMapData (geometry_of_minimal D sm)
    (graphBackedVertexMinimalTaitCounterexample_not_graphTaitColorable D sm)
    a w good.1 l r e

theorem fifteen_passages :
    15 ≤ (Finset.univ.filter (passage A small pt)).card :=
  (entry_count A small pt).trans (Finset.card_le_card fun _ h =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,entry_passage A small pt h⟩)

theorem any_to_large :
    let D := original A small pt
    ∀ z, Valid z → ∃ u, Reached D z u ∧ 7 ≤ (rim D u).card := by
  intro D z a
  obtain ⟨x,h⟩ := Finset.card_pos.mp ((by decide : 0 < 15).trans_le (entry_count A small pt))
  obtain ⟨n,l,b,_⟩ := entry_exit A small pt h
  have five : (rim D x).card = 5 := (entry_good A small pt h).1
  let sm := native A small pt
  exact to_large (m := n.symm) sm.toBridgelessSphericalCubicMapData
    (geometry_of_minimal D sm) a b (show (rim D (left D n)).card = 5 by rw [l]; exact five)

end
end FourColor.Augment.Local.Port.Wheel
