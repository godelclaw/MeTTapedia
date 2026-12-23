import MettapediaFourColor.LocalPortWheelRule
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
  obtain ⟨j,h⟩ := necklaces b
  let e := WheelNeighborhood.around R d (-j).val
  have es : G.degree e.fst = 0 + 5 := by rw [WheelNeighborhood.around_fst]; exact size
  have deg (i : Index 0) : G.degree (petal R e (-i)) = if b (i+j) then 5 else 6 := by
    rw [shift R (MinimalExceptionalEmbedding.cyclic _ _) d size, read]
  have pair (S : Finset (Index 0)) (match_ : Pairing (fun i => b (i+j)) S)
      (disj : ∀ i ∈ S, i+1 ∉ S) (used : S.Nonempty) : False := by
    refine exclude A small pt e es S ?_ disj used
    intro i
    change G.degree (petal R e i) = _
    have a := deg (-i)
    rw [neg_neg] at a
    simpa only [match_ i] using a
  have close {k : ℕ} [NeZero k] (L : Layout 0 k) (ord : L.Ordered)
      {T : Set (Index 0)} (allow : L.Allowed T) (solve : L.Solves T)
      (eq : Acts (fun i => b (i+j)) L) : False :=
    rule A small pt L ord allow solve e es (fun i => (deg i).trans (eq i))
  rcases h with h | h | h | h | h | h | h | h
  · have a := read 0
    have start : b 0 = false := by simpa only [neg_add_cancel] using h (-j)
    rw [start,neg_zero] at a
    exact ne a
  · exact pair _ h (by decide +kernel) (by decide +kernel)
  · exact pair _ h (by decide +kernel) (by decide +kernel)
  · exact close _ Rim56666.order Rim56666.allowed Rim56666.solve h
  · exact close _ Rim56566.order Rim56566.allowed Rim56566.solve h
  · exact close _ Rim55566.order Rim55566.allowed Rim55566.solve h
  · exact close _ Rim56556.order Rim56556.allowed Rim56556.solve h
  · exact close _ Rim55555.order Rim55555.allowed Rim55555.solve h

end
end FourColor.Augment.Local.Port.Wheel
