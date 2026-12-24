import MettapediaFourColor.LocalPortPartitionSelect
import MettapediaFourColor.LocalPortPartitionRule
import MettapediaFourColor.LocalPortRibbonRule
import MettapediaFourColor.LocalPortNecklace
import MettapediaFourColor.ReferenceCurvatureLocalization

/-!
# Every hexagon needs a high neighbour

Read the rotation before choosing the smaller map. Paired runs
use the even wheel directly. A single odd run uses the ribbon.
In the remaining four patterns contract two or three regions
simultaneously. None of the choices uses an exterior colouring.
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
local instance hexRefEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance hexRefAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance hexRefN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance hexRefF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

open Partition in
theorem six_high_neighbour (v : OrbitFace (original A small pt).toRotationSystem)
    (six : (dualGraph A small pt).degree v = 6) :
    ∃ w, (dualGraph A small pt).Adj v w ∧ 7 ≤ (dualGraph A small pt).degree w := by
  by_contra! low
  let G := dualGraph A small pt
  change G.degree v = 6 at six
  obtain ⟨w,link⟩ := (degree_pos_iff_exists_adj (G := G) (v := v)).mp (by omega)
  let R := rotation (original A small pt) (native A small pt)
  let d : G.Dart := ⟨(v,w),link⟩
  have size : G.degree d.fst = 1 + 5 := six
  let b := fun i : Index 1 => decide (G.degree (petal R d (-i)) = 5)
  obtain ⟨j,h⟩ := Partition.select b
  let e := WheelNeighborhood.around R d (-j).val
  have es : G.degree e.fst = 1 + 5 := by rw [WheelNeighborhood.around_fst]; exact size
  let u := fun i : Index 1 => if b (i+j) then 1 else 2
  have read (i : Index 1) : G.degree (petal R e (-i)) = u i + 4 := by
    rw [shift R (MinimalExceptionalEmbedding.cyclic _ _) d size]
    have le : G.degree (petal R d (-(i+j))) < 7 :=
      low _ (EvenWheelBoundaryReading.petal_adjacent R d _)
    have ge : 5 ≤ G.degree (petal R d (-(i+j))) :=
      ReferenceCurvatureLocalization.minimum_degree A small pt _
    simp only [u,b,decide_eq_true_eq]
    split <;> omega
  have pair {p : Finset (Index 1)} (a : Paired u p) : False := by
    apply ReferenceEvenWheelExclusion.exclude A small pt e es p _ (by decide) a.1
    intro i
    have eq := read (-i)
    rw [neg_neg,a.2] at eq
    by_cases h : i ∈ p ∨ i - 1 ∈ p
    · rw [ite_eq_left h] at eq ⊢
      exact eq
    rw [ite_eq_right h] at eq ⊢
    exact eq
  rcases h with c|c|c|c|c|c|c|c|c|c
  · exact pair c
  · exact pair c
  · exact pair c
  · exact pair c
  · exact pair c
  · have nz : NeZero (∑ i, u i) := ⟨fun z => by
      have t : (∑ i, u i) % 2 = 1 := c.2.2.1
      rw [z] at t
      contradiction⟩
    have pos (i) : 0 < u i := by unfold u; split <;> decide
    exact ribbon_rule A small pt (u := u) (k := ∑ i, u i)
      ⟨⟨⟨pos,rfl⟩,c.2.2.1,c.1,c.2.1,c.2.2.2⟩,rfl⟩ e es read
  · exact partition_rule A small pt Rim565666.order Rim565666.valid Rim565666.solve
      e es (fun i => (read i).trans (congrArg (· + 4) (c i)))
  · exact partition_rule A small pt Rim565556.order Rim565556.valid Rim565556.solve
      e es (fun i => (read i).trans (congrArg (· + 4) (c i)))
  · exact partition_rule A small pt Rim566566.order Rim566566.valid Rim566566.solve
      e es (fun i => (read i).trans (congrArg (· + 4) (c i)))
  exact partition_rule A small pt Rim565656.order Rim565656.valid Rim565656.solve
    e es (fun i => (read i).trans (congrArg (· + 4) (c i)))

end
end FourColor.Augment.Local.Port.Wheel
