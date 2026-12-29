import MettapediaFourColor.LocalPortSeamOne

/-!
# Two ties on the five-corner annulus

Write the three corner colours as 0,1,2. With corners 00012, first
try petals 303 at the turns. Failure pins both tied hats to 1 or
both to 2. A switch incident to that colour leaves them fixed.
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
variable {r : Word 5} {i j : Fin 5}

theorem Nudge.left (h : Nudge u v r i) (x : v j = u i) : r j = v j :=
  Classical.byContradiction fun d => (h.colour _ d).1 x

theorem Nudge.right (h : Nudge u v r i) (x : v j = u (i + 1)) : r j = v j :=
  Classical.byContradiction fun d => (h.colour _ d).2.1 x

theorem Nudge.stay (h : Nudge u v r i) (off : i ≠ j) (out : Slide u v i j → False) :
    r j = v j :=
  Classical.byContradiction fun d => out (h.side _ off d).2.2.2.2

theorem Nudge.writes (h : Nudge u v r i) {a b : Ink} (e : v i = a)
    (ok : b ≠ u i ∧ b ≠ u (i + 1) ∧ b ≠ a) : r i = b :=
  h.get ok.1 ok.2.1 (ok.2.2.trans_eq e.symm)

theorem word_eq (v : Word 5) : v = ![v 0,v 1,v 2,v 3,v 4] := by
  funext k
  fin_cases k <;> rfl

abbrev Tries (u v : Word 5) (xs : List ℕ) :=
  xs.any (fun m => decide (FitsRim u v (band m))) = true

theorem Locked.blocks (b : Locked u v) (xs : List ℕ) : ¬Tries u v xs := by
  intro h
  obtain ⟨_,_,p⟩ := List.any_eq_true.mp h
  exact b.denies (of_decide_eq_true p)

theorem long_tie (b : Locked (band 00012) v) : False := by
  obtain ⟨r,l,w⟩ := b.setTo (band 00231) (by decide +kernel)
  have f : r 2 = ink 2 := w 2 (by decide +kernel)
  have g : r 3 = ink 3 := w 3 (by decide +kernel)
  have h : r 4 = ink 1 := w 4 (by decide +kernel)
  have both : r 0 = ink 1 ∧ r 1 = ink 1 ∨ r 0 = ink 2 ∧ r 1 = ink 2 := by
    have d := l.blocks [12303,21303]
    rw [word_eq r,f,g,h] at d
    exact (show ∀ a c : Ink,
      ¬ Tries (band 00012) ![a,c,ink 2,ink 3,ink 1] [12303,21303] →
      a = ink 1 ∧ c = ink 1 ∨ a = ink 2 ∧ c = ink 2 by decide +kernel) _ _ d
  rcases both with ⟨a,c⟩|⟨a,c⟩
  · obtain ⟨s,t⟩ := l.nudge (i := 2) (by decide +kernel)
    apply t.later.denies (x := band 23203)
    have r0 := (t.right (j := 0) a).trans a
    have r1 := (t.right (j := 1) c).trans c
    have r2 : s 2 = ink 3 := t.writes f (by decide +kernel)
    have r3 := (t.fixed (j := 3) (by decide +kernel) (by decide +kernel)).trans g
    have r4 := (t.fixed (j := 4) (by decide +kernel) (by decide +kernel)).trans h
    rw [word_eq s,r0,r1,r2,r3,r4]
    decide +kernel
  obtain ⟨s,t⟩ := l.nudge (i := 4) (by decide +kernel)
  apply t.later.denies (x := band 31301)
  have r0 := (t.left (j := 0) a).trans a
  have r1 := (t.left (j := 1) c).trans c
  have r2 := (t.fixed (j := 2) (by decide +kernel) (by decide +kernel)).trans f
  have r3 := (t.fixed (j := 3) (by decide +kernel) (by decide +kernel)).trans g
  have r4 : s 4 = ink 3 := t.writes h (by decide +kernel)
  rw [word_eq s,r0,r1,r2,r3,r4]
  decide +kernel

end
end FourColor.Augment.Local.Port.Dual.RingWalk
