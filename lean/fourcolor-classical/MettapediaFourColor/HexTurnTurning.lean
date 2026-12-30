import MettapediaFourColor.HexTurnRepairCut
import MettapediaFourColor.HexTurnTriple

/-!
# Recognizing any collection of strings directly from the first palette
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
open FourColor.Augment.Local.Port.Dual.Moment
open FourColor.Augment.Local.Port.Dual
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {l r p q : V → F2} {x y u v : V} {z : Fin 5 → V} {c : F2}

/-- Local tests on the old bit and the proposed set of pentagons.
Either an edge of the set alternates or the exterior edge across a
singleton alternates. No second colour field is an input. -/
structure Turning (G : SimpleGraph V) [G.LocallyFinite] (l : V → F2) (A : V → Prop) : Prop where
  five : ∀ ⦃i⦄, A i → G.degree i = 5
  inner : ∀ ⦃i j⦄, A i → A j → G.Adj i j → l i ≠ l j
  rim : ∀ ⦃i j k⦄, A i → ¬ A j → ¬ A k → G.Adj i j → G.Adj j k → G.Adj k i → l j ≠ l k

def turnOver (l : V → F2) (A : V → Prop) (i : V) :=
  if A i then l i + 1 else l i

variable {A : V → Prop}

theorem marks_turn : Mark l (turnOver l A) = A := by
  funext i
  by_cases a : A i <;> simp [Mark,turnOver,a]

theorem turn_marks : turnOver l (Mark l r) = r := by
  funext i
  by_cases a : l i = r i
  · simp [turnOver,Mark,a]
  exact (ite_eq_left a).trans (common_bit
    (show l i ≠ l i + 1 by simp) a)

variable [G.LocallyFinite] {a : V → Prop}

theorem Turning.thin (t : Turning G l a) : NoTriple G a := by
  intro i j k d e f ij jk ki
  exact t.inner e f jk (common_bit (t.inner d e ij) (t.inner f d ki).symm)

theorem Turning.works (s : WeakField G l) (t : Turning G l a) :
    Wires G l (turnOver l a) := by
  refine ⟨s,?_,by rw [marks_turn]; exact t.five,by rw [marks_turn]; exact t.thin⟩
  intro i j k ij jk ki eq eq'
  have all := eq.trans eq'
  have flip ⦃u v⦄ (e : G.Adj u v) (f : a u) (g : a v)
      (w : turnOver l a u = turnOver l a v) : False := by
    rw [turnOver,turnOver,ite_eq_left f,ite_eq_left g] at w
    exact t.inner f g e (add_right_cancel w)
  have single ⦃x y z⦄ (e : G.Adj x y) (f : G.Adj y z) (g : G.Adj z x)
      (b : a x) (c : ¬ a y) (d : ¬ a z)
      (w : turnOver l a y = turnOver l a z) : False := by
    rw [turnOver,turnOver,ite_eq_right c,ite_eq_right d] at w
    exact t.rim b c d e f g w
  by_cases m : a i
  · by_cases n : a j
    · exact flip ij m n eq
    by_cases o : a k
    · exact flip ki o m all.symm
    exact single ij jk ki m n o eq'
  by_cases n : a j
  · by_cases o : a k
    · exact flip jk n o eq'
    exact single jk ki ij n o m all.symm
  by_cases o : a k
  · exact single ki ij jk o m n eq
  simp only [turnOver,ite_eq_right m,ite_eq_right n,ite_eq_right o] at eq eq'
  exact s ij jk ki eq eq'

variable [Finite V] (geo : WheelGeometricDomain.Data R)
include geo

theorem Wires.turning (h : Wires G l r) : Turning G l (Mark l r) where
  five := h.deg
  inner := fun _ _ i j e => h.old_stripe geo i j e
  rim := fun _ _ _ a b c e f g => outside_edge h.s h.t a e f g.symm
    (Classical.byContradiction b) (Classical.byContradiction c)

theorem turning_iff (s : WeakField G l) :
    Turning G l A ↔ Wires G l (turnOver l A) := by
  refine ⟨Turning.works s,fun h => ?_⟩
  simpa only [marks_turn] using h.turning geo

end
end FourColor.HexTurn
