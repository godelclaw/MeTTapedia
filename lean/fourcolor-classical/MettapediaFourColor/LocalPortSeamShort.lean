import MettapediaFourColor.LocalPortSeamLong

/-!
# The two shorter tied arcs

At 00011 a marked short tie would be pinned. Give the two turn
hats the other marked colour. Changing the first of them would
force the neighbouring long tie to change. Sliding that turn onto
the long tie contradicts the choice of colour. Once the short tie
is unmarked, the long ties cannot change either.
-/
namespace FourColor.Augment.Local.Port.Dual.RingWalk
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Crown
variable {u v : Word 5}
variable {i : Fin 5} {r : Word 5}

private theorem dual (d : Bend (band 00011) i) : i = 2 ∨ i = 4 :=
  (show ∀ j, Bend (band 00011) j → j = 2 ∨ j = 4 by decide +kernel) _ d

private theorem pin3 (n : Nudge (band 00011) v r i) : r 3 = v 3 := by
  apply n.stay (by rcases dual n.onTurn with rfl|rfl <;> decide +kernel)
  intro x
  rcases dual n.onTurn with rfl|rfl
  · obtain ⟨w,l,m⟩ := slide_row (by decide +kernel) x 0 (r := band 00001) (by decide +kernel)
    exact (long_clear l).2.2 ((m 2).1.mpr
      (n.start.atTurn (by decide +kernel) (i := 2) (by decide +kernel)))
  obtain ⟨w,l,m⟩ := slide_row (by decide +kernel) x 4 (r := band 00001) (by decide +kernel)
  exact (long_clear l).1 ((m 0).1.mpr
    (n.start.atTurn (by decide +kernel) (i := 4) (by decide +kernel)))

private theorem equalTest (l : Locked (band 00011) v) (same : v 2 = v 4)
    (m : Mark (v 1)) : v 1 = v 2 := by
  have t := l.atTurn (by decide +kernel) (i := 2) (by decide +kernel)
  have f := short_test l (t.imp (fun a => ⟨a,same.symm.trans a⟩)
    (fun a => ⟨a,same.symm.trans a⟩))
  exact (f.resolve_left (fun g => g.2 m)).2

private theorem force3 (n : Nudge (band 00011) v r 2) (e : r 1 ≠ v 1) :
    Mark (v 3) ∧ (v 2 = v 4 → v 3 = v 2) := by
  have s := (n.side 1 (by decide +kernel) e).2.2.2.2
  obtain ⟨w,l,k⟩ := slide_row (by decide +kernel) s 2 (r := band 00011) (by decide +kernel)
  have f := n.start.atTurn (by decide +kernel) (i := 2) (by decide +kernel)
  have g := n.start.atTurn (by decide +kernel) (i := 4) (by decide +kernel)
  have mw := (short_marks l).mp ((k 0).1.mpr f)
  have mv : Mark (v 3) := (k 1).1.mp mw
  refine ⟨mv,fun same => ?_⟩
  have m : Mark (v 1) := (k 4).1.mp (l.atTurn (by decide +kernel)
    (i := 4) (by decide +kernel))
  have p : w 4 = v 2 := ((k 4).2 m).trans (equalTest n.start same m)
  have q : w 2 = v 2 := ((k 2).2 g).trans same.symm
  have y := equalTest l (q.trans p.symm) mw
  exact ((k 1).2 mv).symm.trans (y.trans q)

private theorem flat3 (b : Locked (band 00011) v)
    (same : v 2 = v 4) (m : Mark (v 3)) : v 3 = v 2 := by
  obtain ⟨r,n⟩ := b.nudge (i := 2) (by decide +kernel)
  have a := n.start.atTurn (by decide +kernel) (i := 4) (by decide +kernel)
  have c := n.later.atTurn (by decide +kernel) (i := 2) (by decide +kernel)
  have d := n.fixed (j := 4) (by decide +kernel) (by decide +kernel)
  have ne := n.changes.trans_eq (same.trans d.symm)
  have p := ends_test n.later ((show ∀ x y, Mark x → Mark y → x ≠ y →
    x = ink 2 ∧ y = ink 3 ∨ x = ink 3 ∧ y = ink 2 by decide +kernel)
    _ _ c (d.symm ▸ a) ne) ((pin3 n).symm ▸ m)
  have m' : Mark (v 1) := (n.marks (by decide +kernel) 1).mp (p.2.symm ▸ c)
  have e := equalTest b same m'
  exact (force3 n (fun eq => n.changes (p.2.symm.trans (eq.trans e)))).2 same

theorem short_unmarked (b : Locked (band 00011) v) : ¬ Mark (v 3) := by
  intro m
  obtain ⟨r,l,s,t,g⟩ := b.hold (by decide +kernel) 3
    (fun h _ => pin3 h) (band 00202) (by decide +kernel)
  obtain ⟨w,y,p,q,f⟩ := b.hold (by decide +kernel) 3
    (fun h _ => pin3 h) (band 00303) (by decide +kernel)
  have a : r 2 = ink 2 := g 2 (by decide +kernel)
  have c : r 4 = ink 2 := g 4 (by decide +kernel)
  have d : w 2 = ink 3 := f 2 (by decide +kernel)
  have e : w 4 = ink 3 := f 4 (by decide +kernel)
  have x := flat3 l (a.trans c.symm) ((s 3).mpr m)
  have z := flat3 y (d.trans e.symm) ((p 3).mpr m)
  exact (show ink 2 ≠ ink 3 by decide +kernel)
    ((x.trans a).symm.trans (t.trans (q.symm.trans (z.trans d))))

private theorem pin1 (n : Nudge (band 00011) v r i) : r 1 = v 1 := by
  rcases dual n.onTurn with rfl|rfl
  · exact Classical.byContradiction fun e => short_unmarked n.start (force3 n e).1
  apply n.stay (by decide +kernel)
  intro x
  obtain ⟨w,l,k⟩ := slide_row (by decide +kernel) x 3 (r := band 00001) (by decide +kernel)
  exact (long_clear l).2.1 ((k 1).1.mpr
    (n.start.atTurn (by decide +kernel) (i := 4) (by decide +kernel)))

theorem short_clear (b : Locked (band 00011) v) :
    ¬ Mark (v 0) ∧ ¬ Mark (v 1) ∧ ¬ Mark (v 3) := by
  suffices clear : ¬ Mark (v 1) from
    ⟨mt (short_marks b).mp clear,clear,short_unmarked b⟩
  intro m
  obtain ⟨r,l,s,t,g⟩ := b.hold (by decide +kernel) 1
    (fun h _ => pin1 h) (band 00202) (by decide +kernel)
  obtain ⟨w,y,p,q,f⟩ := b.hold (by decide +kernel) 1
    (fun h _ => pin1 h) (band 00303) (by decide +kernel)
  have a : r 2 = ink 2 := g 2 (by decide +kernel)
  have c : r 4 = ink 2 := g 4 (by decide +kernel)
  have d : w 2 = ink 3 := f 2 (by decide +kernel)
  have e : w 4 = ink 3 := f 4 (by decide +kernel)
  have x := equalTest l (a.trans c.symm) ((s 1).mpr m)
  have z := equalTest y (d.trans e.symm) ((p 1).mpr m)
  exact (show ink 2 ≠ ink 3 by decide +kernel)
    ((x.trans a).symm.trans (t.trans (q.symm.trans (z.trans d))))

end
end FourColor.Augment.Local.Port.Dual.RingWalk
