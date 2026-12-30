import MettapediaFourColor.HexTurnWires

/-!
# An orientation with at most one incoming edge at a changed pentagon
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

/-- Direct a changed edge towards its zero end if the two common
neighbours have the same bit, towards its one end otherwise. -/
def Arrow (R : Data G) (l r : V → F2) (x y : V) :=
  Mark l r x ∧ Mark l r y ∧ G.Adj x y ∧ (r y = 0 ↔ EqualSides R r y x)

theorem opp_entries {a b d : F2} (n : b ≠ d) : ¬ (b = a ↔ a = d) := by
  intro t
  by_cases e : b = a
  · exact n (e.trans (t.mp e))
  exact n (common_bit (Ne.symm e) (fun u => e (t.mpr u)))

section
variable [G.LocallyFinite] (geo : WheelGeometricDomain.Data R) (h : Web G l r)
include geo h

theorem Web.distinct_sides [Finite V] (five : G.degree x = 5) (dx : Mark l r x)
    (dy : Mark l r y) (du : Mark l r u)
    (a : G.Adj x y) (b : G.Adj x u) (n : y ≠ u) :
    ¬ (EqualSides R r x y ↔ EqualSides R r x u) := by
  obtain ⟨z,t,rfl⟩ := RimAt.around geo five a
  obtain ⟨p,q,m⟩ := h.far geo dx t dy
  obtain ⟨i,rfl⟩ := t.covers b
  rw [sides_at t,sides_at t]
  fin_cases i
  · exact (n rfl).elim
  · exact (du p).elim
  · have d : r (z 3) ≠ r (z 4) := h.edges geo dx t 3 (m.resolve_left du) q
    exact opp_entries d.symm
  · have d : r (z 1) ≠ r (z 2) := h.edges geo dx t 1 p (m.resolve_right du)
    exact fun e => opp_entries d.symm e.symm
  exact (du q).elim

theorem Web.oriented [Finite V] (dx : Mark l r x) (dy : Mark l r y)
    (e : G.Adj x y) : Arrow R l r x y ∨ Arrow R l r y x := by
  by_cases ok : r y = 0 ↔ EqualSides R r y x
  · exact .inl ⟨dx,dy,e,ok⟩
  have neq := h.stripe geo dx dy e
  refine .inr ⟨dy,dx,e.symm,?_,?_⟩
  · intro a
    by_contra b
    exact ok ⟨fun d => (neq (a.trans d.symm)).elim,
      fun v => (b (v.swap geo.triangular)).elim⟩
  intro a
  exact (one_of_two neq 0).elim Eq.symm fun b =>
    (ok ⟨fun _ => a.swap geo.triangular,fun _ => b.symm⟩).elim

theorem Web.tip_rim (dx : Mark l r x) (o : RimAt R x z)
    (d : Mark l r (z 0)) (tip : Tip G l r x) :
    (∀ i, i ≠ (0 : Fin 5) → l (z i) = r (z i)) ∧
    r (z 1) = r (z 3) ∧ r (z 2) = r (z 4) ∧ r (z 1) ≠ r (z 2) := by
  have fixed (i : Fin 5) (ne : i ≠ 0) : l (z i) = r (z i) :=
    Classical.byContradiction fun c =>
      ne (o.dist (tip (o.spoke i) c (o.spoke 0) d))
  have a := h.edges geo dx o 1 (fixed 1 (by decide)) (fixed 2 (by decide))
  have b := h.edges geo dx o 2 (fixed 2 (by decide)) (fixed 3 (by decide))
  have c := h.edges geo dx o 3 (fixed 3 (by decide)) (fixed 4 (by decide))
  exact ⟨fixed,common_bit a.symm b,common_bit b.symm c,a⟩

theorem Web.source [Finite V] (five : G.degree x = 5) (is0 : r x = 0) (t : Tip G l r x)
    (a : Arrow R l r y x) : False := by
  obtain ⟨z,o,rfl⟩ := RimAt.around geo five a.2.2.1.symm
  have e := (sides_at o 0).mp (a.2.2.2.mp is0)
  obtain ⟨_,_,p,d⟩ := h.tip_rim geo a.2.1 o a.1 t
  exact d (p.trans e).symm

end

variable [G.LocallyFinite] (geo : WheelGeometricDomain.Data R) (h : Wires G l r)
include geo h

theorem Wires.distinct_sides [Finite V] (dx : Mark l r x)
    (dy : Mark l r y) (du : Mark l r u)
    (a : G.Adj x y) (b : G.Adj x u) (n : y ≠ u) :
    ¬ (EqualSides R r x y ↔ EqualSides R r x u) :=
  h.web.distinct_sides geo (h.deg dx) dx dy du a b n

theorem Wires.incoming [Finite V] (a : Arrow R l r y x) (b : Arrow R l r u x) : y = u := by
  by_contra n
  exact h.distinct_sides geo a.2.1 a.1 b.1 a.2.2.1.symm b.2.2.1.symm n
    (a.2.2.2.symm.trans b.2.2.2)

theorem Wires.oriented [Finite V] (dx : Mark l r x) (dy : Mark l r y)
    (e : G.Adj x y) : Arrow R l r x y ∨ Arrow R l r y x :=
  h.web.oriented geo dx dy e

theorem Wires.tip_rim (dx : Mark l r x) (o : RimAt R x z)
    (d : Mark l r (z 0)) (tip : Tip G l r x) :
    (∀ i, i ≠ (0 : Fin 5) → l (z i) = r (z i)) ∧
    r (z 1) = r (z 3) ∧ r (z 2) = r (z 4) ∧ r (z 1) ≠ r (z 2) :=
  h.web.tip_rim geo dx o d tip

theorem Wires.source [Finite V] (is0 : r x = 0) (t : Tip G l r x)
    (a : Arrow R l r y x) : False :=
  h.web.source geo (h.deg a.2.1) is0 t a

end
end FourColor.HexTurn
