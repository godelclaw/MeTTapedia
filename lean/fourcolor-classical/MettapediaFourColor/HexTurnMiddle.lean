import MettapediaFourColor.HexTurnPath

/-!
# The same shade comparison belongs to both ends of a middle edge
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

/-- Covering the comparison at x in palette c means that all its
unchanged neighbours of that palette receive a single shade. -/
def CoverAt (G : SimpleGraph V) (l r : V → F2) (c : F2) (p : V → F2) (x : V) :=
  ∀ ⦃u v⦄, G.Adj x u → G.Adj x v → l u = r u → l v = r v →
    r u = c → r v = c → p u = p v

def Shading (G : SimpleGraph V) (r : V → F2) (c : F2) (p : V → F2) :=
  ∀ ⦃x y⦄, G.Adj x y → r x = c → r y = c → p x ≠ p y

/-- Two nonadjacent positions on a pentagon flank one position.
The other two positions are adjacent. -/
private theorem short_gap :
    ∀ i j : Fin 5, i ≠ j → i + 1 ≠ j → j + 1 ≠ i →
      ∃ k : Fin 5, (i = k + 4 ∧ j = k + 1) ∨ (i = k + 1 ∧ j = k + 4) := by
  decide +kernel

private theorem leftover :
    ∀ k j : Fin 5, j ≠ k + 4 → j ≠ k → j ≠ k + 1 → j = k + 2 ∨ j = k + 3 := by
  decide +kernel

section
variable [G.LocallyFinite] (geo : WheelGeometricDomain.Data R) (h : Web G l r)
include geo h

theorem Web.between (dx : Mark l r x) (t : ¬ Tip G l r x)
    (a : RimAt R x z) (k : Fin 5)
    (u : l (z (k + 4)) = r (z (k + 4))) (v : l (z (k + 1)) = r (z (k + 1))) :
    Mark l r (z k) := by
  by_contra absent
  have far {y} (e : G.Adj x y) (m : Mark l r y) : y = z (k + 2) ∨ y = z (k + 3) := by
    obtain ⟨j,rfl⟩ := a.covers e
    have choices := leftover k j (by rintro rfl; exact m u)
      (by rintro rfl; exact absent m) (by rintro rfl; exact m v)
    exact choices.imp (congrArg z) (congrArg z)
  have clash : Mark l r (z (k + 2)) → Mark l r (z (k + 3)) → False := by
    intro m n
    exact h.thin dx m n (a.spoke _) (by
      rw [show k + 3 = k + 2 + 1 by omega]
      exact a.edge geo.triangular _) (a.spoke _).symm
  apply t
  intro i j e a' f b'
  rcases far e a' with rfl|rfl <;> rcases far f b' with rfl|rfl
  · rfl
  · exact (clash a' b').elim
  · exact (clash b' a').elim
  rfl

/-- At an internal vertex, two outside neighbours of the same
palette always share another marked neighbour. -/
theorem Web.across [Finite V] (five : G.degree x = 5) (dx : Mark l r x) (t : ¬ Tip G l r x)
    (xu : G.Adj x u) (xv : G.Adj x v) (fu : l u = r u) (fv : l v = r v)
    (eq : r u = r v) (n : u ≠ v) :
    ∃ y, G.Adj x y ∧ Mark l r y ∧ G.Adj y u ∧ G.Adj y v := by
  obtain ⟨z,a,rfl⟩ := RimAt.around geo five xu
  obtain ⟨j,rfl⟩ := a.covers xv
  have no (e : G.Adj (z 0) (z j)) : False := h.edge dx xu e xv fu fv eq
  have one : 0 + 1 ≠ j := by rintro rfl; exact no (a.edge geo.triangular 0)
  have other : j + 1 ≠ 0 := by
    intro u
    exact no (u ▸ (a.edge geo.triangular j).symm)
  obtain ⟨k,gap⟩ := short_gap _ _ (fun e => n (congrArg z e)) one other
  have left : G.Adj (z k) (z (k + 4)) := by
    have e := (a.edge geo.triangular (k + 4)).symm
    rw [show k + 4 + 1 = k by omega] at e
    exact e
  have right := a.edge geo.triangular k
  refine ⟨z k,a.spoke k,?_⟩
  rcases gap with ⟨e,f⟩|⟨e,f⟩ <;> (rw [e] at fu; rw [f] at fv; rw [e,f])
  · exact ⟨h.between geo dx t a k fu fv,left,right⟩
  exact ⟨h.between geo dx t a k fv fu,right,left⟩

end

variable [G.LocallyFinite] (geo : WheelGeometricDomain.Data R) (h : Wires G l r)
include geo h

theorem Wires.between (dx : Mark l r x) (t : ¬ Tip G l r x)
    (a : RimAt R x z) (k : Fin 5)
    (u : l (z (k + 4)) = r (z (k + 4))) (v : l (z (k + 1)) = r (z (k + 1))) :
    Mark l r (z k) :=
  h.web.between geo dx t a k u v

theorem Wires.across [Finite V] (dx : Mark l r x) (t : ¬ Tip G l r x)
    (xu : G.Adj x u) (xv : G.Adj x v) (fu : l u = r u) (fv : l v = r v)
    (eq : r u = r v) (n : u ≠ v) :
    ∃ y, G.Adj x y ∧ Mark l r y ∧ G.Adj y u ∧ G.Adj y v :=
  h.web.across geo (h.deg dx) dx t xu xv fu fv eq n

end
end FourColor.HexTurn
