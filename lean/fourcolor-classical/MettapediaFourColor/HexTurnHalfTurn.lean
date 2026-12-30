import MettapediaFourColor.HexTurnHalf

/-!
# Orienting the disk and reading the eight triangles
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open FourColor.Augment.Local.Port.Wheel.Parallel
open FourColor.Augment.Local.Port.Vertex.Exchange.Star.Double
open FourColor.Augment.Local.Port.Height.Flood
open FourColor.Augment.Local.Straight.Surround.Toll Fin.NatCast
variable {V : Type} {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  {p q : V} {z : Fin 8 → V}

variable {I : Type} {d : I → Fin 8 → V} {l r : V → F2}

def halfTurn (z : Fin 8 → V) : Fin 8 → V :=
  ![z 1,z 0,z 5,z 6,z 7,z 2,z 3,z 4]

theorem halfTurn_core (z : Fin 8 → V) : core (halfTurn z) = core z := by
  funext v
  exact propext (or_comm (a := v = z 1) (b := v = z 0))

theorem halfTurn_chart (h : disk.Chart R z) : disk.Chart R (halfTurn z) := by
  constructor
  · intro c
    change Fin 2 at c
    fin_cases c
    · exact h.size (1 : Fin 2)
    exact h.size (0 : Fin 2)
  intro c i
  change Fin 2 at c
  fin_cases c <;> change Fin 5 at i <;> fin_cases i
  exacts [h.turn (1 : Fin 2) (1 : Fin 5),h.turn (1 : Fin 2) (2 : Fin 5),
    h.turn (1 : Fin 2) (3 : Fin 5),
    h.turn (1 : Fin 2) (4 : Fin 5),h.turn (1 : Fin 2) (0 : Fin 5),h.turn (0 : Fin 2) (4 : Fin 5),
    h.turn (0 : Fin 2) (0 : Fin 5),h.turn (0 : Fin 2) (1 : Fin 5),
    h.turn (0 : Fin 2) (2 : Fin 5),h.turn (0 : Fin 2) (3 : Fin 5)]

/-- Orient the chart towards a zero common neighbour when there is one. -/
def faceZero (l : V → F2) (z : Fin 8 → V) : Fin 8 → V :=
  if l (z 2) = 0 then z else halfTurn z

theorem faceZero_core (z : Fin 8 → V) : core (faceZero l z) = core z := by
  unfold faceZero
  split
  · rfl
  exact halfTurn_core _

theorem faceZero_prefers (z : Fin 8 → V) (ne : l (faceZero l z 2) ≠ l (faceZero l z 5)) :
    l (faceZero l z 2) = 0 := by
  unfold faceZero at *
  by_cases h : l (z 2) = 0
  · rw [ite_eq_left h]
    exact h
  rw [ite_eq_right h] at ne ⊢
  change l (z 5) ≠ l (z 2) at ne
  exact common_bit ne.symm h

def orient (d : I → Fin 8 → V) (l : V → F2) := faceZero l ∘ d

theorem orient_core (d : I → Fin 8 → V) (l : V → F2) :
    removed (orient d l) = removed d := by
  funext w
  simp only [removed,orient,Function.comp_apply,faceZero_core]

theorem ArrayOfPairs.orient (h : ArrayOfPairs R d) (l : V → F2) :
    ArrayOfPairs R (HexTurn.orient d l) := by
  constructor
  · intro i
    change disk.Chart R (faceZero l (d i))
    unfold faceZero
    split
    · exact h.chart _
    exact halfTurn_chart (h.chart _)
  intro i j ne x y
  simp only [HexTurn.orient,Function.comp_apply,faceZero_core]
  exact h.free _ _ ne _ _

variable [Finite V] (geo : WheelGeometricDomain.Data R)
include geo in
theorem eight (h : disk.Chart R z) (f : WeakField G l) :
    EightFaces (l (z 0)) (l (z 1)) (l (z 2)) (l (z 3)) (l (z 4))
      (l (z 5)) (l (z 6)) (l (z 7)) := by
  have t := row_twin geo h
  have e : G.Adj (z 0) (z 1) := (t.one _).mpr (by simp)
  have f0 := (t.one (z 2)).mpr (by simp)
  have f1 := (t.one (z 3)).mpr (by simp)
  have f2 := (t.one (z 4)).mpr (by simp)
  have f3 := (t.one (z 5)).mpr (by simp)
  have g3 := (t.two (z 5)).mpr (by simp)
  have g4 := (t.two (z 6)).mpr (by simp)
  have g5 := (t.two (z 7)).mpr (by simp)
  have g0 := (t.two (z 2)).mpr (by simp)
  have rim := h.sides geo room
  refine ⟨?_,⟨f f0 (rim (0 : Fin 6)).2.2 f1.symm,
    f f1 (rim (1 : Fin 6)).2.2 f2.symm,f f2 (rim (2 : Fin 6)).2.2 f3.symm⟩,
    f g3 (rim (3 : Fin 6)).2.2 g4.symm,f g4 (rim (4 : Fin 6)).2.2 g5.symm,
    f g5 (rim (5 : Fin 6)).2.2 g0.symm⟩
  intro xy
  exact ⟨f e.symm f0 g0.symm xy.symm,f e.symm f3 g3.symm xy.symm⟩

end
end FourColor.HexTurn
