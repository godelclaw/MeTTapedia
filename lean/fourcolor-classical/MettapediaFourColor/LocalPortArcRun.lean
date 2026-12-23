import MettapediaFourColor.LocalPortArcRule
import MettapediaFourColor.LocalPortArcShort
import MettapediaFourColor.LocalPortFanRule

/-!
# A run of three fives needs a second high vertex

Look from the middle five towards their common neighbour. If its
other two neighbours both had degree at most six, the arc facing
away from the common neighbour would fit one of the open repairs.
There is no bound on the degree across the opening.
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
local instance arcRunEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance arcRunAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance arcRunN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance arcRunF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _
open Arc

theorem facing (d : (dualGraph A small pt).Dart)
    (degree : (dualGraph A small pt).degree d.fst = 5)
    (r : Index 0 → ℕ)
    (read : ∀ i, (dualGraph A small pt).degree
      (petal (rotation (original A small pt) (native A small pt)) d (-i)) = r i)
    (start : r 0 = 5) (endpt : r 3 = 5)
    (left : r 1 = 5 ∨ r 1 = 6) (right : r 2 = 5 ∨ r 2 = 6) : False := by
  rcases left with a|a <;> rcases right with b|b
  · obtain ⟨i,ne,_,bad⟩ := fan_gap A small pt (n := 0) d degree 1
    have low (j : Index 0) (h : j ≠ last 0) : r j = 5 := by
      fin_cases j
      · exact start
      · exact a
      · exact b
      · exact endpt
      exact False.elim (h rfl)
    have m : -i ≠ last 0 := fun h => ne (by rw [← neg_neg i,h,neg_last])
    have ok := (read (-i)).trans (low (-i) m)
    rw [neg_neg] at ok
    exact bad ok
  · refine arc_rule A small pt _ Arc5565.span Arc5565.ok Arc5565.solve
      (by decide +kernel) d degree ?_
    intro i hi
    rw [read]
    fin_cases i
    · exact start
    · exact a
    · exact b
    · exact endpt
    exact False.elim (hi rfl)
  · refine arc_rule A small pt _ Arc5655.span Arc5655.ok Arc5655.solve
      (by decide +kernel) d degree ?_
    intro i hi
    rw [read]
    fin_cases i
    · exact start
    · exact a
    · exact b
    · exact endpt
    exact False.elim (hi rfl)
  refine arc_rule A small pt _ Arc5665.span Arc5665.ok Arc5665.solve
    (by decide +kernel) d degree ?_
  intro i hi
  rw [read]
  fin_cases i
  · exact start
  · exact a
  · exact b
  · exact endpt
  exact False.elim (hi rfl)

theorem second_high {x y : OrbitFace (original A small pt).toRotationSystem}
    (five : (dualGraph A small pt).degree x = 5) (xy : (dualGraph A small pt).Adj x y)
    (both : ∀ z, (dualGraph A small pt).Adj x z → (dualGraph A small pt).Adj y z →
      (dualGraph A small pt).degree z = 5) :
    ∃ z, (dualGraph A small pt).Adj x z ∧ z ≠ y ∧ 7 ≤ (dualGraph A small pt).degree z := by
  by_contra! h
  let G := dualGraph A small pt
  let R := rotation (original A small pt) (native A small pt)
  have geo := Native.geometry (original A small pt) (native A small pt)
  let e : G.Dart := ⟨(x,y),xy⟩
  let d := R.vertexRotation.symm e
  have move : R.vertexRotation d = e := R.vertexRotation.apply_symm_apply _
  have fst : d.fst = x :=
    (R.vertexRotation_fst d).symm.trans (congrArg (fun r : G.Dart => r.fst) move)
  have deg : G.degree d.fst = 0 + 5 := by rw [fst]; exact five
  let p := fun i : Index 0 => petal R d (-i)
  have py : p 4 = y := by
    change petal R d (-(4 : Index 0)) = _
    rw [show -(4 : Index 0) = 1 by decide +kernel]
    change (WheelNeighborhood.around R d 1).snd = _
    rw [WheelNeighborhood.around,pow_one,move]
  have spoke (i) : G.Adj x (p i) := fst ▸ EvenWheelBoundaryReading.petal_adjacent R d (-i)
  have common (i : Index 0) (a : -i = -(4 : Index 0) + 1 ∨ -(4 : Index 0) = -i + 1) :
      G.degree (p i) = 5 :=
    both _ (spoke i) (py ▸ (EvenWheelBoundaryReading.petal_edge_iff R d geo.cyclic deg
      geo.triangular geo.triangle_facial (-(4 : Index 0)) (-i)).mpr a)
  have low (i : Index 0) (ne : i ≠ 4) : G.degree (p i) = 5 ∨ G.degree (p i) = 6 := by
    have small : G.degree (p i) < 7 :=
      h _ (spoke i) (fun eq => ne (neg_injective
        (EvenWheelBoundaryReading.petal_injective R d geo.cyclic deg (eq.trans py.symm))))
    have large : 5 ≤ G.degree (p i) := geo.minimum_degree _
    omega
  exact facing A small pt d deg (fun i => G.degree (p i)) (fun _ => rfl)
    (common 0 (by decide +kernel)) (common 3 (by decide +kernel))
    (low 1 (by decide +kernel)) (low 2 (by decide +kernel))

end
end FourColor.Augment.Local.Port.Wheel
