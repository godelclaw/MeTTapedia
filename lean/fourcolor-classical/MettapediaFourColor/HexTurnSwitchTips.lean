import MettapediaFourColor.HexTurnSwitches

/-!
# At most one comparison per end of each component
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

theorem Tip.reverse (t : Tip G l r x) : Tip G r l x :=
  fun _ _ ij m ik n => t ij (Ne.symm m) ik (Ne.symm n)

theorem Along.reverse (a : Along G l r x y) : Along G r l x y := by
  induction a with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail ⟨Ne.symm e.1,Ne.symm e.2.1,e.2.2⟩

variable [G.LocallyFinite] [Finite V] (geo : WheelGeometricDomain.Data R)
  (h : Wires G l r)
include h

omit [Finite V] in
theorem Wires.reverse : Wires G r l :=
  ⟨h.t,h.s,fun _ e => h.deg (Ne.symm e),
    fun _ _ _ a b c => h.thin (Ne.symm a) (Ne.symm b) (Ne.symm c)⟩

include geo

theorem Wires.at_most_one_zero (dx : Mark l r x) (t : Tip G l r x)
    (zero : r x = 0) (a : Along G l r x y)
    (u : Tip G l r y) (zy : r y = 0) : y = x := by
  have P := h.path geo dx zero t
  apply P.unique _ zy u
  clear u zy
  induction a with
  | refl => exact P.start
  | tail _ e ih => exact P.stays ih e.2.2 e.2.1

theorem Wires.at_most_one_tip (dx : Mark l r x) (dy : Mark l r y)
    (t : Tip G l r x) (u : Tip G l r y) (a : Along G l r x y)
    (same : r x = r y) : y = x := by
  by_cases z : r x = 0
  · exact h.at_most_one_zero geo dx t z a u (same.symm.trans z)
  have f : l x = 0 := common_bit (Ne.symm dx) z
  have g : l y = 0 := common_bit (Ne.symm dy) (same ▸ z)
  exact h.reverse.at_most_one_zero geo (Ne.symm dx) t.reverse f a.reverse u.reverse g

/-- At each tip the required test is one equality between two distinct sites. -/
theorem Wires.tip_test (c : F2) (dx : Mark l r x) (t : Tip G l r x) :
    ∃ a b, a ≠ b ∧ Posts G l r c x a b ∧
      ∀ p, CoverAt G l r c p x ↔ p a = p b := by
  obtain ⟨y,e,d⟩ := follow geo h.s h.t dx (h.deg dx)
  obtain ⟨s,o,rfl⟩ := RimAt.around geo (h.deg dx) e
  obtain ⟨f,j,k,n⟩ := h.tip_rim geo dx o d t
  have make {a b : Fin 5} (ne : a ≠ b) (nz : a ≠ 0) (nz' : b ≠ 0)
      (u : r (s a) = c) (v : r (s b) = c)
      (only : ∀ i, i ≠ (0 : Fin 5) → r (s i) = c → i = a ∨ i = b) :
      ∃ i j, i ≠ j ∧ Posts G l r c x i j ∧ ∀ p, CoverAt G l r c p x ↔ p i = p j := by
    have post : Posts G l r c x (s a) (s b) :=
      ⟨o.spoke _,o.spoke _,f _ nz,f _ nz',u,v⟩
    refine ⟨_,_,o.dist.ne ne,post,fun p => ⟨fun cp => posts_iff.mp cp post,?_⟩⟩
    intro eq i j xi xj fi fj ri rj
    obtain ⟨i,rfl⟩ := o.covers xi
    obtain ⟨j,rfl⟩ := o.covers xj
    rcases only i (by rintro rfl; exact d fi) ri with rfl|rfl <;>
      rcases only j (by rintro rfl; exact d fj) rj with rfl|rfl <;>
        first | rfl | exact eq | exact eq.symm
  rcases one_of_two n c with a|a
  · refine make (a := 1) (b := 3) (by decide) (by decide) (by decide)
      a.symm (j.symm.trans a.symm) ?_
    intro i ne eq
    fin_cases i
    · exact (ne rfl).elim
    · exact .inl rfl
    · exact (n (a.symm.trans eq.symm)).elim
    · exact .inr rfl
    · exact (n (a.symm.trans (eq.symm.trans k.symm))).elim
  refine make (a := 2) (b := 4) (by decide) (by decide) (by decide)
    a.symm (k.symm.trans a.symm) ?_
  intro i ne eq
  fin_cases i
  · exact (ne rfl).elim
  · exact (n (eq.trans a)).elim
  · exact .inl rfl
  · exact (n (j.trans (eq.trans a))).elim
  · exact .inr rfl

end
end FourColor.HexTurn
