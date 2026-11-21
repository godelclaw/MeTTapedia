import MettapediaFourColor.FiveRimOuterGeometry
import MettapediaFourColor.ClosedFanRetainedHatQuotient

/-!
# Retained-hat geometry in an actual all-five eleven-rim

The native spherical rotation supplies the entire outer circuit. Ten rim
vertices are the paired petals; the remaining rim vertex is the common
end. Its whole induced exterior star consists of the two end hats. The
first five hats are independent, while the last hat and closing edge are
retained. These are geometric statements, independent of any colouring.
-/
namespace FourColor.ClosedElevenFanRecognition

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
open ClosedPairedFanConstant

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

private theorem alternating_independent : ∀ i j : Fin 5, ¬ (cycleGraph 11).Adj
    ⟨2 * i.val,by omega⟩ ⟨2 * j.val,by omega⟩ := by decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 11) (tri : Triangular rotation)
  (five : ∀ i : Fin 11, G.degree (PuncturedStarReturns.rim rotation d i) = 5)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

local notation "A" => PuncturedStarReturns.rim rotation d (n := 6)
local notation "B" => FiveRimAnnulus.boundary rotation d cyclic arity tri (n := 6)

def keep : Set V := {v | v ≠ d.fst ∧ ∀ i : Fin 10, v ≠ A ⟨i.val + 1,by omega⟩}
abbrev Exterior := ↥(keep rotation d)
abbrev graph := G.induce (keep rotation d)

omit [DecidableEq V] in
include cyclic arity in
theorem tip_kept : A 0 ∈ keep rotation d := by
  refine ⟨(EvenWheelBoundaryReading.petal_adjacent rotation d 0).ne.symm,?_⟩
  intro i same
  have index := EvenWheelBoundaryReading.petal_injective rotation d cyclic arity same
  have value := congrArg Fin.val index
  change 0 = i.val + 1 at value
  omega

include five sphere low in
theorem outer_kept (i : Fin 11) : B i ∈ keep rotation d :=
  ⟨FiveRimAnnulus.boundary_ne_hub rotation d cyclic arity tri five i,
    fun j => FiveRimAnnulus.boundary_ne_rim rotation d cyclic arity tri five sphere low
      i ⟨j.val + 1,by omega⟩⟩

def port : Fin 12 → Exterior rotation d :=
  Fin.cases ⟨A 0,tip_kept rotation d cyclic arity⟩
    (fun i => ⟨B i,outer_kept rotation d cyclic arity tri five sphere low i⟩)

theorem tip_value : (port rotation d cyclic arity tri five sphere low (tip (m := 5))).val =
    A 0 := rfl

theorem hat_value (i : Fin 6) :
    (port rotation d cyclic arity tri five sphere low (hat (m := 5) i)).val =
      B ⟨2 * i.val,by omega⟩ := by
  have same : hat (m := 5) i = (⟨2 * i.val,by omega⟩ : Fin 11).succ := Fin.ext rfl
  rw [same]
  rfl

theorem free_value (i : Fin 5) :
    (port rotation d cyclic arity tri five sphere low (free (m := 5) i)).val =
      B ⟨2 * i.val + 1,by omega⟩ := by
  have same : free (m := 5) i = (⟨2 * i.val + 1,by omega⟩ : Fin 11).succ := Fin.ext rfl
  rw [same]
  rfl

include degrees in
theorem injective : Function.Injective (port rotation d cyclic arity tri five sphere low) := by
  intro i j
  refine Fin.cases ?_ (fun a => ?_) i
  · refine Fin.cases ?_ (fun b => ?_) j
    · intro _; rfl
    · intro same
      have equal := congrArg Subtype.val same
      exact (FiveRimAnnulus.boundary_ne_rim rotation d cyclic arity tri five sphere low
        b 0 equal.symm).elim
  · refine Fin.cases ?_ (fun b => ?_) j
    · intro same
      have equal := congrArg Subtype.val same
      exact (FiveRimAnnulus.boundary_ne_rim rotation d cyclic arity tri five sphere low
        a 0 equal).elim
    · intro same
      apply congrArg Fin.succ
      exact FiveRimAnnulus.boundary_injective rotation d cyclic arity tri five sphere low
        degrees (congrArg Subtype.val same)

include degrees in
theorem independent (i j : Fin 5) :
    ¬ (graph (G := G) rotation d).Adj
      (port rotation d cyclic arity tri five sphere low (hat (m := 5) i.castSucc))
      (port rotation d cyclic arity tri five sphere low (hat (m := 5) j.castSucc)) := by
  intro edge
  change G.Adj
    (port rotation d cyclic arity tri five sphere low (hat (m := 5) i.castSucc)).val
    (port rotation d cyclic arity tri five sphere low (hat (m := 5) j.castSucc)).val at edge
  rw [hat_value,hat_value] at edge
  exact alternating_independent i j ((FiveRimOuterGeometry.boundary_adj rotation d cyclic arity tri
    five sphere low degrees _ _).mp edge)

theorem tip_edge : (graph (G := G) rotation d).Adj
    (port rotation d cyclic arity tri five sphere low (tip (m := 5)))
    (port rotation d cyclic arity tri five sphere low (hat (m := 5) 5)) := by
  change G.Adj
    (port rotation d cyclic arity tri five sphere low (tip (m := 5))).val
    (port rotation d cyclic arity tri five sphere low (hat (m := 5) 5)).val
  rw [tip_value,hat_value]
  change G.Adj (A 0) (B 10)
  simpa only [show (0 : Fin 11) - 1 = 10 from rfl] using
    (FiveRimAnnulus.inner_corner rotation d cyclic arity tri five 0).1

include degrees in
theorem last_edge : (graph (G := G) rotation d).Adj
    (port rotation d cyclic arity tri five sphere low (free (m := 5) 4))
    (port rotation d cyclic arity tri five sphere low (hat (m := 5) 5)) := by
  change G.Adj
    (port rotation d cyclic arity tri five sphere low (free (m := 5) 4)).val
    (port rotation d cyclic arity tri five sphere low (hat (m := 5) 5)).val
  rw [free_value,hat_value]
  exact (FiveRimOuterGeometry.boundary_adj rotation d cyclic arity tri five sphere low
    degrees 9 10).mpr (by decide)

theorem tip_star (v : Exterior rotation d)
    (edge : (graph (G := G) rotation d).Adj
      (port rotation d cyclic arity tri five sphere low (tip (m := 5))) v) :
    v = port rotation d cyclic arity tri five sphere low (hat (m := 5) 0) ∨
      v = port rotation d cyclic arity tri five sphere low (hat (m := 5) 5) := by
  change G.Adj (A 0) v.val at edge
  rcases FiveRimAnnulus.neighbours rotation d cyclic arity tri five 0 v.val edge with
    next | hub | previous | left | right
  · exact (v.property.2 0 next).elim
  · exact (v.property.1 hub).elim
  · exact (v.property.2 9 previous).elim
  · exact Or.inr (Subtype.ext (by rw [hat_value]; exact left))
  · exact Or.inl (Subtype.ext (by rw [hat_value]; exact right))

end
end FourColor.ClosedElevenFanRecognition
