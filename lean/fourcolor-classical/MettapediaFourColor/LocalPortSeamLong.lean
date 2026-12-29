import MettapediaFourColor.LocalPortSeamTrials

/-!
# The long tied arc

Both spacings constrain the marks even before any colours are chosen.
A marked outer end of the three-tie arc cannot change. Sliding a turn
there would violate one of those constraints. But opposite prescriptions
on the two turns would require opposite colours at that very site.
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

theorem long_marks (b : Locked (band 00001) v) :
    (Mark (v 1) ↔ Mark (v 0) ∨ Mark (v 2)) ∧ ¬ (Mark (v 0) ∧ Mark (v 2)) := by
  obtain ⟨r,l,s,t⟩ := b.steer (by decide +kernel) (band 00023) (by decide +kernel)
  have f : r 3 = ink 2 := t 3 (by decide +kernel)
  have g : r 4 = ink 3 := t 4 (by decide +kernel)
  rw [← s 0,← s 1,← s 2]
  rcases long_test l (.inl ⟨f,g⟩) with ⟨a,c,d⟩|⟨a,c,d⟩|⟨a,c,d⟩
  · simp [a,c,d]
  · rw [a,c,g]
    exact ⟨iff_of_true (.inr rfl) (.inl (.inr rfl)),fun e => d e.2⟩
  rw [c,d,f]
  exact ⟨iff_of_true (.inl rfl) (.inr (.inl rfl)),fun e => a e.1⟩

theorem short_marks (b : Locked (band 00011) v) :
    Mark (v 0) ↔ Mark (v 1) := by
  obtain ⟨r,l,s,t⟩ := b.steer (by decide +kernel) (band 00202) (by decide +kernel)
  have f : r 2 = ink 2 := t 2 (by decide +kernel)
  have g : r 4 = ink 2 := t 4 (by decide +kernel)
  rw [← s 0,← s 1]
  rcases short_test l (.inl ⟨f,g⟩) with ⟨a,c⟩|⟨a,c⟩
  · exact iff_of_false a c
  rw [a,c]

private theorem left_pin (n : Nudge (band 00001) v r i) (h : Mark (v 0)) :
    r 0 = v 0 := by
  have ⟨a,d⟩ := long_marks n.start
  have mid := a.mpr (.inl h)
  have other : ¬ Mark (v 2) := fun p => d ⟨h,p⟩
  have e : i = 3 ∨ i = 4 :=
    (show ∀ j, Bend (band 00001) j → j = 3 ∨ j = 4 by decide +kernel) _ n.onTurn
  apply n.stay (by rcases e with rfl|rfl <;> decide +kernel)
  intro x
  rcases e with rfl|rfl
  · obtain ⟨w,l,m⟩ := slide_row (by decide +kernel) x 1 (r := band 00001) (by decide +kernel)
    exact (long_marks l).2 ⟨(m 0).1.mpr mid,(m 2).1.mpr
      (n.start.atTurn (by decide +kernel) (i := 3) (by decide +kernel))⟩
  obtain ⟨w,l,m⟩ := slide_row (by decide +kernel) x 1 (r := band 00011) (by decide +kernel)
  exact other ((m 1).1.mp ((short_marks l).mp ((m 0).1.mpr mid)))

private theorem right_pin (n : Nudge (band 00001) v r i) (h : Mark (v 2)) :
    r 2 = v 2 := by
  have ⟨a,d⟩ := long_marks n.start
  have mid := a.mpr (.inr h)
  have other : ¬ Mark (v 0) := fun p => d ⟨p,h⟩
  have e : i = 3 ∨ i = 4 :=
    (show ∀ j, Bend (band 00001) j → j = 3 ∨ j = 4 by decide +kernel) _ n.onTurn
  apply n.stay (by rcases e with rfl|rfl <;> decide +kernel)
  intro x
  rcases e with rfl|rfl
  · obtain ⟨w,l,m⟩ := slide_row (by decide +kernel) x 0 (r := band 00011) (by decide +kernel)
    exact other ((m 0).1.mp ((short_marks l).mpr ((m 1).1.mpr mid)))
  obtain ⟨w,l,m⟩ := slide_row (by decide +kernel) x 4 (r := band 00001) (by decide +kernel)
  exact (long_marks l).2 ⟨(m 0).1.mpr
    (n.start.atTurn (by decide +kernel) (i := 4) (by decide +kernel)),(m 2).1.mpr mid⟩

theorem long_clear (b : Locked (band 00001) v) :
    ¬ Mark (v 0) ∧ ¬ Mark (v 1) ∧ ¬ Mark (v 2) := by
  have left : ¬ Mark (v 0) := by
    intro m
    obtain ⟨r,l,f,d,g⟩ := b.hold (by decide +kernel) 0
      (fun h a => left_pin h ((a 0).mpr m)) (band 00023) (by decide +kernel)
    obtain ⟨s,t,j,e,k⟩ := b.hold (by decide +kernel) 0
      (fun h a => left_pin h ((a 0).mpr m)) (band 00032) (by decide +kernel)
    have a : r 4 = ink 3 := g 4 (by decide +kernel)
    have c : s 4 = ink 2 := k 4 (by decide +kernel)
    have p : r 0 = r 4 :=
      ((long_test l (.inl ⟨g 3 (by decide +kernel),a⟩)).resolve_left
        (fun z => z.1 ((f 0).mpr m)) |>.resolve_right (fun z => z.1 ((f 0).mpr m))).1
    have q : s 0 = s 4 :=
      ((long_test t (.inr ⟨k 3 (by decide +kernel),c⟩)).resolve_left
        (fun z => z.1 ((j 0).mpr m)) |>.resolve_right (fun z => z.1 ((j 0).mpr m))).1
    exact (show ink 3 ≠ ink 2 by decide +kernel)
      ((p.trans a).symm.trans (d.trans (e.symm.trans (q.trans c))))
  have right : ¬ Mark (v 2) := by
    intro m
    obtain ⟨r,l,f,d,g⟩ := b.hold (by decide +kernel) 2
      (fun h a => right_pin h ((a 2).mpr m)) (band 00023) (by decide +kernel)
    obtain ⟨s,t,j,e,k⟩ := b.hold (by decide +kernel) 2
      (fun h a => right_pin h ((a 2).mpr m)) (band 00032) (by decide +kernel)
    have a : r 3 = ink 2 := g 3 (by decide +kernel)
    have c : s 3 = ink 3 := k 3 (by decide +kernel)
    have p : r 2 = r 3 :=
      ((long_test l (.inl ⟨a,g 4 (by decide +kernel)⟩)).resolve_left
        (fun z => z.2.2 ((f 2).mpr m)) |>.resolve_left (fun z => z.2.2 ((f 2).mpr m))).2.2
    have q : s 2 = s 3 :=
      ((long_test t (.inr ⟨c,k 4 (by decide +kernel)⟩)).resolve_left
        (fun z => z.2.2 ((j 2).mpr m)) |>.resolve_left (fun z => z.2.2 ((j 2).mpr m))).2.2
    exact (show ink 2 ≠ ink 3 by decide +kernel)
      ((p.trans a).symm.trans (d.trans (e.symm.trans (q.trans c))))
  exact ⟨left,fun h => ((long_marks b).1.mp h).elim left right,right⟩

end
end FourColor.Augment.Local.Port.Dual.RingWalk
