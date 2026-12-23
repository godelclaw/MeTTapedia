import MettapediaFourColor.LocalPortWheelRule
import MettapediaFourColor.LocalPortAllFive
import MettapediaFourColor.LocalPortJointExclusion
import MettapediaFourColor.LocalPortNecklace
import MettapediaFourColor.LocalPortCrownSupply

/-!
# Every pentagon needs a high neighbour

Choose a first spoke, read the five degrees, then choose the seams
before applying minimality. The quotient may have other degrees.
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
local instance (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj := Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance : Fintype (OrbitFace (original A small pt).toRotationSystem) := Fintype.ofFinite _

theorem high_neighbour (v : OrbitFace (original A small pt).toRotationSystem)
    (five : (dualGraph A small pt).degree v = 5) :
    ∃ w, (dualGraph A small pt).Adj v w ∧ 7 ≤ (dualGraph A small pt).degree w := by
  by_contra! low
  obtain ⟨w,link,ne⟩ := Dual.Crown.contact A small pt v five
  let G := dualGraph A small pt
  let R := rotation (original A small pt) (native A small pt)
  let d : G.Dart := ⟨(v,w),link⟩
  have size : G.degree d.fst = 0 + 5 := five
  let b := fun i : Index 0 => decide (G.degree (petal R d (-i)) = 5)
  have read (i : Index 0) : G.degree (petal R d (-i)) = if b i then 5 else 6 := by
    have le : G.degree (petal R d (-i)) < 7 := low _ (EvenWheelBoundaryReading.petal_adjacent R d _)
    have ge : 5 ≤ G.degree (petal R d (-i)) :=
      ReferenceCurvatureLocalization.minimum_degree A small pt _
    simp only [b,decide_eq_true_eq]
    split <;> omega
  have start : b 0 = true := by
    have a := read 0
    rw [neg_zero] at a
    cases e : b 0
    · rw [e] at a
      exact False.elim (ne a)
    rfl
  by_cases all : ∀ i, b i = true
  · refine rule A small pt _ (Thread.order 0) (Thread.allowed 0) (Thread.solve 0) d size ?_
    intro i
    rw [read,all]
    rfl
  obtain ⟨j,h⟩ := necklaces b start all
  let e := WheelNeighborhood.around R d (-j).val
  have es : G.degree e.fst = 0 + 5 := by rw [WheelNeighborhood.around_fst]; exact size
  have deg (i : Index 0) : G.degree (petal R e (-i)) = if b (i+j) then 5 else 6 := by
    rw [shift R (MinimalExceptionalEmbedding.cyclic _ _) d size, read]
  have close {k : ℕ} [NeZero k] {L : Layout 0 k} (numbered : Row.Numbered L)
      {T : Set (Index 0)} (solve : L.Solves T)
      (shape : Row.Under L T (widths (fun i => b (i+j)))) : False := by
    obtain ⟨r,nz,E,eq,ord,allow,repair⟩ := Row.realize numbered solve shape
    refine rule A small pt E ord allow repair e es ?_
    intro i
    rw [deg,eq]
    unfold widths
    split <;> rfl
  rcases h with h | h | h
  · exact close Rim56666.numbered Rim56666.solve h
  · exact close Rim56566.numbered Rim56566.solve h
  exact close Rim56556.numbered Rim56556.solve h

end
end FourColor.Augment.Local.Port.Wheel
