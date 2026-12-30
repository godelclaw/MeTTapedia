import MettapediaFourColor.HexTurnTerminal
import MettapediaFourColor.HexTurnFault

/-!
# The only deletions needed in an old palette are the marked tips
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

/-- Only marked tips are removed from the original palette graph. -/
def Retains (G : SimpleGraph V) (l r : V → F2) (c : F2) (x : V) :=
  l x = c ∧ (l x = r x ∨ ¬ Tip G l r x)

def Stems (G : SimpleGraph V) (l r : V → F2) (c : F2) (p : V → F2) :=
  ∀ ⦃x y⦄, G.Adj x y → Retains G l r c x → Retains G l r c y → p x ≠ p y

def Agrees (l r p q : V → F2) := ∀ i, l i = r i → p i = q i

theorem Agrees.cover (a : Agrees l r p q) (t : CoverAt G l r c p x) :
    CoverAt G l r c q x := by
  intro u v xu xv fu fv cu cv
  rw [← a u fu,← a v fv]
  exact t xu xv fu fv cu cv

variable [G.LocallyFinite] [Finite V] (geo : WheelGeometricDomain.Data R) (h : Wires G l r)
include geo h

/-- Two equal-palette flanks of a marked edge rule out a tip at either end. -/
theorem Wires.middle_flanks (dx : Mark l r x) (dy : Mark l r y) (xy : G.Adj x y)
    (xu : G.Adj x u) (xv : G.Adj x v) (yu : G.Adj y u) (yv : G.Adj y v)
    (e : r u = r v) (n : u ≠ v) : ¬ Tip G l r y := by
  intro tip
  obtain ⟨z,o,rfl⟩ := RimAt.around geo (h.deg dy) xy.symm
  obtain ⟨_,_,a,b⟩ := h.tip_rim geo dy o dx tip
  have ne : r (z 1) ≠ r (z 4) := fun j => b (j.trans a.symm)
  have both (i : V) (f : G.Adj (z 0) i) (g : G.Adj y i) : i = z 1 ∨ i = z 4 := by
    rcases geo.triangle_facial _ _ _ (o.spoke 0) f g.symm with j|j
    · exact .inr (corner_right_unique j (o.order 4))
    exact .inl (corner_left_unique j (o.order 0))
  rcases both u xu yu with rfl|rfl <;> rcases both v xv yv with rfl|rfl
  · exact n rfl
  · exact ne e
  · exact ne e.symm
  exact n rfl

theorem Wires.peel (s : Stems G l r c p) : FrameShade G l r c p := by
  have keep (i : V) (f : l i = r i) (j : r i = c) : Retains G l r c i :=
    ⟨f.trans j,.inl f⟩
  refine ⟨fun i j f g ij a b => s ij (keep i f a) (keep j g b),?_⟩
  intro i d m a b ia ib fa fb ca cb
  have ra := keep _ fa ca
  have rb := keep _ fb cb
  by_cases eq : a = b
  · rw [eq]
  obtain ⟨j,ij,dj,ja,jb⟩ := h.across geo d m ia ib fa fb (ca.trans cb.symm) eq
  rcases one_of_two (h.old_stripe geo d dj ij) c with u|u
  · have ri : Retains G l r c i := ⟨u.symm,.inr m⟩
    exact common_bit (s ia ri ra) (s ib ri rb)
  have m' := h.middle_flanks geo d dj ij ia ib ja jb (ca.trans cb.symm) eq
  have rj : Retains G l r c j := ⟨u.symm,.inr m'⟩
  exact common_bit (s ja rj ra) (s jb rj rb)

theorem Wires.keep_middle (s : FrameShade G l r c p) :
    ∃ q, Stems G l r c q ∧ Agrees l r p q := by
  have place (x) : ∃ b : F2, Mark l r x → Retains G l r c x →
      ∀ y, G.Adj x y → l y = r y → r y = c → b ≠ p y := by
    by_cases ok : Mark l r x ∧ Retains G l r c x
    · obtain ⟨b,t⟩ := (s.2 ok.1 (ok.2.2.resolve_left ok.1)).place
      exact ⟨b,fun _ _ => t⟩
    exact ⟨0,fun u v => (ok ⟨u,v⟩).elim⟩
  choose v hv using place
  let q (x) := if l x = r x then p x else v x
  have old (x) (eq : l x = r x) : q x = p x := by simp [q,eq]
  refine ⟨q,?_,fun i f => (old i f).symm⟩
  intro x y e a b
  by_cases fx : l x = r x
  · rw [old x fx]
    have rx := fx.symm.trans a.1
    by_cases fy : l y = r y
    · rw [old y fy]
      exact s.1 fx fy e rx (fy.symm.trans b.1)
    simp only [q,ite_eq_right fy]
    exact (hv y fy b x e.symm fx rx).symm
  by_cases fy : l y = r y
  · rw [old y fy]
    simp only [q,ite_eq_right fx]
    exact hv x fx a y e fy (fy.symm.trans b.1)
  exact (h.old_stripe geo fx fy e (a.1.trans b.1.symm)).elim

end
end FourColor.HexTurn
