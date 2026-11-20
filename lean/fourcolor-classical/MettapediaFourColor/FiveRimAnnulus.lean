import MettapediaFourColor.PuncturedStarGeometry
import MettapediaFourColor.AnnularFacePassages

/-!
# The outer facial row of an actual all-five rim

A hub's degree-five neighbours each have two remaining outer neighbours.
The actual star rotations identify consecutive outer positions across rim
edges. The chordless rim keeps them outside the hub and rim. Consecutive
facial corners then supply the native annular passages.
-/
namespace FourColor.FiveRimAnnulus
open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
open PuncturedStarReturns (rim)
open EvenWheelBoundaryReading (Index)
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) {n : ℕ}
  (cyclic : rotation.IsVertexwiseCyclic) (arity : G.degree d.fst = n + 5)
  (tri : Triangular rotation)

abbrev base (i : Index n) : G.Dart := EvenWheelBoundaryReading.base rotation d cyclic arity tri i
def turn (i : Index n) (k : ℕ) : G.Dart := (rotation.vertexRotation ^ k)
  (base rotation d cyclic arity tri i)
def boundary (i : Index n) : V := (turn rotation d cyclic arity tri i 4).snd

variable (five : ∀ i : Index n, G.degree (rim rotation d i) = 5)

theorem source (i : Index n) (k : ℕ) :
    (turn rotation d cyclic arity tri i k).fst = rim rotation d i :=
  FacialStarCompletion.pow_fst rotation (base rotation d cyclic arity tri i) k

include five in
theorem positions_injective (i : Index n) : Function.Injective
    (fun k : Fin 5 => (turn rotation d cyclic arity tri i k.val).snd) :=
  WheelNeighborhood.neighbor_injective rotation (base rotation d cyclic arity tri i)
    cyclic (five i) (by decide)

theorem zero (i : Index n) : (turn rotation d cyclic arity tri i 0).snd =
    rim rotation d (i + 1) := rfl

theorem one (i : Index n) : (turn rotation d cyclic arity tri i 1).snd = d.fst :=
  EvenWheelBoundaryReading.around_one rotation d cyclic arity tri i

theorem two (i : Index n) : (turn rotation d cyclic arity tri i 2).snd =
    rim rotation d (i - 1) :=
  EvenWheelBoundaryReading.around_two rotation d cyclic arity tri i

include five in
theorem three (i : Index n) : (turn rotation d cyclic arity tri i 3).snd =
    boundary rotation d cyclic arity tri (i - 1) := by
  have same := EvenWheelBoundaryReading.last_seam rotation d cyclic arity tri (i - 1)
  rw [five,sub_add_cancel] at same
  exact same.symm

include five in
theorem period (i : Index n) : turn rotation d cyclic arity tri i 5 =
    base rotation d cyclic arity tri i := by
  have back := FacialStarCompletion.pow_degree rotation cyclic (base rotation d cyclic arity tri i)
  change (rotation.vertexRotation ^ G.degree (rim rotation d i)) _ = _ at back
  rwa [five] at back

theorem corner (i : Index n) (k : ℕ) : Corner rotation (rim rotation d i)
    (turn rotation d cyclic arity tri i k).snd
    (turn rotation d cyclic arity tri i (k + 1)).snd := by
  refine ⟨?_,?_,?_⟩
  · simpa only [← source rotation d cyclic arity tri i k] using
      (turn rotation d cyclic arity tri i k).adj
  · simpa only [← source rotation d cyclic arity tri i (k + 1)] using
      (turn rotation d cyclic arity tri i (k + 1)).adj
  · have start : (⟨(rim rotation d i,(turn rotation d cyclic arity tri i k).snd),
        by simpa only [← source rotation d cyclic arity tri i k] using
          (turn rotation d cyclic arity tri i k).adj⟩ : G.Dart) =
        turn rotation d cyclic arity tri i k := by
      apply Dart.ext
      exact Prod.ext (source rotation d cyclic arity tri i k).symm rfl
    rw [start]
    apply Dart.ext
    apply Prod.ext
    · exact (rotation.vertexRotation_fst _).trans (source rotation d cyclic arity tri i k)
    · change (rotation.vertexRotation (turn rotation d cyclic arity tri i k)).snd =
        (turn rotation d cyclic arity tri i (k + 1)).snd
      exact congrArg (fun a : G.Dart => a.snd)
        (WheelNeighborhood.around_step rotation (base rotation d cyclic arity tri i) k)

include five in
theorem inner_corner (i : Index n) : Corner rotation (rim rotation d i)
    (boundary rotation d cyclic arity tri (i - 1))
    (boundary rotation d cyclic arity tri i) := by
  simpa only [three rotation d cyclic arity tri five,boundary] using
    corner rotation d cyclic arity tri i 3

include five in
theorem last_corner (i : Index n) : Corner rotation (rim rotation d i)
    (boundary rotation d cyclic arity tri i) (rim rotation d (i + 1)) := by
  simpa only [boundary,period rotation d cyclic arity tri five,base,
    EvenWheelBoundaryReading.base] using
    corner rotation d cyclic arity tri i 4

include five in
theorem boundary_ne_hub (i : Index n) : boundary rotation d cyclic arity tri i ≠ d.fst := by
  intro same
  have equal := (positions_injective rotation d cyclic arity tri five i)
    (a₁ := 4) (a₂ := 1) (same.trans (one rotation d cyclic arity tri i).symm)
  exact (by decide : (4 : Fin 5) ≠ 1) equal

variable [DecidableEq V] (sphere : SphericalSixStarSupply.Sphere G rotation)
  (low : ∀ v, 5 ≤ G.degree v)

include five sphere low in
theorem boundary_ne_rim (i j : Index n) :
    boundary rotation d cyclic arity tri i ≠ rim rotation d j := by
  intro same
  have adjacent : G.Adj (rim rotation d i) (rim rotation d j) := by
    rw [← same]
    exact (last_corner rotation d cyclic arity tri five i).1
  have relation := (PuncturedStarGeometry.supplied rotation d sphere arity low five i j).mp adjacent
  rcases cycleGraph_adj.mp relation with previous | next
  · have equal : j = i - 1 := by
      apply eq_sub_iff_add_eq.mpr
      simpa only [add_comm] using (sub_eq_iff_eq_add.mp previous).symm
    have clash := positions_injective rotation d cyclic arity tri five i (a₁ := 4) (a₂ := 2)
      (same.trans (by
        change rim rotation d j = (turn rotation d cyclic arity tri i 2).snd
        rw [equal,two]))
    exact (by decide : (4 : Fin 5) ≠ 2) clash
  · have equal : j = i + 1 := by
      simpa only [add_comm] using sub_eq_iff_eq_add.mp next
    have clash := positions_injective rotation d cyclic arity tri five i (a₁ := 4) (a₂ := 0)
      (same.trans (by
        change rim rotation d j = (turn rotation d cyclic arity tri i 0).snd
        rw [equal,zero]))
    exact (by decide : (4 : Fin 5) ≠ 0) clash

def reverseRim (i : Index n) : V := rim rotation d (-i)
def reverseBoundary (i : Index n) : V := boundary rotation d cyclic arity tri (-i - 1)

omit [DecidableEq V] in
include five in
theorem cells : AnnularFacePassages.Cells rotation (reverseRim rotation d)
    (reverseBoundary rotation d cyclic arity tri) where
  previous j := by
    have h := Corner.rotate rotation tri (inner_corner rotation d cyclic arity tri five (-j))
    have index : -(j - 1) - 1 = -j := by abel
    simpa only [reverseBoundary,reverseRim,index] using h
  middle j := by
    have h := Corner.rotate rotation tri (last_corner rotation d cyclic arity tri five (-j - 1))
    have first : -j - 1 + 1 = -j := by abel
    have second : -(j + 1) = -j - 1 := by abel
    simpa only [reverseBoundary,reverseRim,first,second] using h
  next j := by
    have h := Corner.rotate rotation tri (Corner.rotate rotation tri
      (inner_corner rotation d cyclic arity tri five (-j - 1)))
    have index : -(j + 1) = -j - 1 := by abel
    simpa only [reverseBoundary,reverseRim,index] using h

include five sphere low in
theorem boundary_injective
    (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6) :
    Function.Injective (boundary rotation d cyclic arity tri) := by
  have reversed : Function.Injective (reverseBoundary rotation d cyclic arity tri) := by
    apply AnnularFacePassages.boundary_injective rotation (reverseRim rotation d)
      (reverseBoundary rotation d cyclic arity tri) (cells rotation d cyclic arity tri five)
    · intro i j same
      exact neg_injective (EvenWheelBoundaryReading.petal_injective rotation d cyclic arity same)
    · intro i j
      exact boundary_ne_rim rotation d cyclic arity tri five sphere low (-i - 1) (-j)
    · exact sphere
    · intro i
      rcases degrees _ (boundary_ne_hub rotation d cyclic arity tri five (-i - 1)) with a | b
      · exact Or.inl ((G.degree_instance_independent _ _ _).trans a)
      · exact Or.inr ((G.degree_instance_independent _ _ _).trans b)
  intro i j same
  have indices := reversed (a₁ := -i - 1) (a₂ := -j - 1) (by
    have first : -(-i - 1) - 1 = i := by abel
    have second : -(-j - 1) - 1 = j := by abel
    simpa only [reverseBoundary,first,second] using same)
  calc
    i = -(-i - 1) - 1 := by abel
    _ = -(-j - 1) - 1 := congrArg (fun k : Index n => -k - 1) indices
    _ = j := by abel

omit [DecidableEq V] in
include five in
theorem neighbours (i : Index n) (v : V) (adjacent : G.Adj (rim rotation d i) v) :
    v = rim rotation d (i + 1) ∨ v = d.fst ∨ v = rim rotation d (i - 1) ∨
      v = boundary rotation d cyclic arity tri (i - 1) ∨
      v = boundary rotation d cyclic arity tri i := by
  obtain ⟨k,bound,equal⟩ := FacialStarCompletion.covers rotation cyclic
    (base rotation d cyclic arity tri i) (⟨(rim rotation d i,v),adjacent⟩ : G.Dart) rfl
  have value : (turn rotation d cyclic arity tri i k).snd = v :=
    congrArg (fun a : G.Dart => a.snd) equal
  change k < G.degree (rim rotation d i) at bound
  rw [five] at bound
  interval_cases k
  · exact Or.inl (value.symm.trans (zero rotation d cyclic arity tri i))
  · exact Or.inr (Or.inl (value.symm.trans (one rotation d cyclic arity tri i)))
  · exact Or.inr (Or.inr (Or.inl (value.symm.trans (two rotation d cyclic arity tri i))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      (value.symm.trans (three rotation d cyclic arity tri five i)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr value.symm)))

omit [DecidableEq V] in
include five in
theorem outer_first (i : Index n) : Corner rotation
    (boundary rotation d cyclic arity tri i)
    (boundary rotation d cyclic arity tri (i + 1)) (rim rotation d (i + 1)) := by
  simpa only [add_sub_cancel_right] using Corner.rotate rotation tri
    (inner_corner rotation d cyclic arity tri five (i + 1))

omit [DecidableEq V] in
include five in
theorem outer_middle (i : Index n) : Corner rotation
    (boundary rotation d cyclic arity tri i)
    (rim rotation d (i + 1)) (rim rotation d i) :=
  Corner.rotate rotation tri (last_corner rotation d cyclic arity tri five i)

omit [DecidableEq V] in
include five in
theorem outer_last (i : Index n) : Corner rotation
    (boundary rotation d cyclic arity tri i)
    (rim rotation d i) (boundary rotation d cyclic arity tri (i - 1)) :=
  Corner.rotate rotation tri (Corner.rotate rotation tri
    (inner_corner rotation d cyclic arity tri five i))

end
end FourColor.FiveRimAnnulus
