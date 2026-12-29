import MettapediaFourColor.LocalPortSeamTwo

/-!
# Separated ties

With corners 00112, aim twice at one tied site while holding the
other in colour 2. Once both are pinned to 2, the switch at 01 is
safe. Any coupled change would let that turn slide onto one of the
tied positions, giving the previous long-tie case.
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
private theorem twin (b : Locked (band 00112) v) :
    ∃ r, Locked (band 00112) r ∧ r 0 = ink 2 ∧ r 1 = ink 2 ∧ r 2 = ink 2 ∧
        r 3 = ink 3 ∧ r 4 = ink 1 := by
  obtain ⟨r,l,w⟩ := b.setTo (band 02003) (by decide +kernel)
  have f : r 1 = ink 2 := w 1 (by decide +kernel)
  have g : r 3 = ink 0 := w 3 (by decide +kernel)
  have h : r 4 = ink 3 := w 4 (by decide +kernel)
  have a : r 0 = ink 2 := by
    have d := l.blocks [23031,23231]
    rw [word_eq r,f,g,h] at d
    exact (show ∀ x y : Ink,
      ¬ Tries (band 00112) ![x,ink 2,y,ink 0,ink 3] [23031,23231] →
      x = ink 2 by decide +kernel) _ _ d
  obtain ⟨s,t⟩ := l.nudge (i := 4) (by decide +kernel)
  have s0 := (t.left (j := 0) a).trans a
  have s1 := (t.fixed (j := 1) (by decide +kernel) (by decide +kernel)).trans f
  have s3 := (t.fixed (j := 3) (by decide +kernel) (by decide +kernel)).trans g
  have s4 : s 4 = ink 1 := t.writes h (by decide +kernel)
  obtain ⟨m,n⟩ := t.later.nudge (i := 3) (by decide +kernel)
  have m0 := (n.right (j := 0) s0).trans s0
  have m1 := (n.fixed (j := 1) (by decide +kernel) (by decide +kernel)).trans s1
  have m3 : m 3 = ink 3 := n.writes s3 (by decide +kernel)
  have m4 := (n.fixed (j := 4) (by decide +kernel) (by decide +kernel)).trans s4
  refine ⟨m,n.later,m0,m1,?_,m3,m4⟩
  have d := n.later.blocks [13203,23203]
  rw [word_eq m,m0,m1,m3,m4] at d
  exact (show ∀ x : Ink,
    ¬ Tries (band 00112) ![ink 2,ink 2,x,ink 3,ink 1] [13203,23203] →
    x = ink 2 by decide +kernel) _ d

private theorem past {j : Fin 5} (s : Slide (band 00112) v 1 j) (e : j = 0 ∨ j = 2) :
    False := by
  rcases e with rfl|rfl
  · obtain ⟨_,l⟩ := (Locked.rotate s 1).rewriteRow (r := band 00012) (by decide +kernel)
    exact long_tie l
  obtain ⟨_,l⟩ := Locked.rewriteRow s (r := band 00012) (by decide +kernel)
  exact long_tie l

theorem split_ties (b : Locked (band 00112) v) : False := by
  obtain ⟨r,l,a,f,d,g,h⟩ := twin b
  obtain ⟨s,t⟩ := l.nudge (i := 1) (by decide +kernel)
  have s0 := (t.stay (j := 0) (by decide +kernel) (fun z => past z (.inl rfl))).trans a
  have s1 : s 1 = ink 3 := t.writes f (by decide +kernel)
  have s2 := (t.stay (j := 2) (by decide +kernel) (fun z => past z (.inr rfl))).trans d
  have s3 := (t.fixed (j := 3) (by decide +kernel) (by decide +kernel)).trans g
  have s4 := (t.fixed (j := 4) (by decide +kernel) (by decide +kernel)).trans h
  obtain ⟨m,n⟩ := t.later.nudge (i := 4) (by decide +kernel)
  have m0 := (n.left (j := 0) s0).trans s0
  have m1 := (n.fixed (j := 1) (by decide +kernel) (by decide +kernel)).trans s1
  have m2 := (n.left (j := 2) s2).trans s2
  have m3 := (n.fixed (j := 3) (by decide +kernel) (by decide +kernel)).trans s3
  have m4 : m 4 = ink 3 := n.writes s4 (by decide +kernel)
  apply n.later.denies (x := band 32301)
  rw [word_eq m,m0,m1,m2,m3,m4]
  decide +kernel

end
end FourColor.Augment.Local.Port.Dual.RingWalk
