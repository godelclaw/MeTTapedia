import MettapediaFourColor.LocalPortSeamLock

/-!
# Steering with an invariant on the other sites

A prescription may use facts about the tied hats, provided the facts
survive all switches that can actually couple a turn to a tie.
-/
namespace FourColor.Augment.Local.Port.Dual.RingWalk
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
variable {n : ℕ} [NeZero n] {u v r : Word n} {i j : Fin n}

structure Nudge (u v r : Word n) (i : Fin n) : Prop where
  start : Locked u v
  later : Locked u r
  onTurn : Bend u i
  changes : r i ≠ v i
  side : ∀ j, i ≠ j → r j ≠ v j →
    ¬ Bend u j ∧ v j ≠ u i ∧ v j ≠ u (i + 1) ∧ r j = v j + (u i + u (i + 1)) ∧ Slide u v i j

theorem Nudge.fixed (h : Nudge u v r i) (e : i ≠ j) (c : Bend u j) : r j = v j :=
  Classical.byContradiction fun d => (h.side j e d).1 c

theorem Nudge.colour (h : Nudge u v r i) (j : Fin n) (d : r j ≠ v j) :
    v j ≠ u i ∧ v j ≠ u (i + 1) ∧ r j = v j + (u i + u (i + 1)) := by
  by_cases e : i = j
  · subst j
    have ⟨a,b⟩ := h.start.valid i
    have ⟨c,f⟩ := h.later.valid i
    exact ⟨a,b,(show ∀ x y a b : Ink, x ≠ y → a ≠ x → a ≠ y → b ≠ x → b ≠ y →
      b ≠ a → b = a + (x+y) by decide +kernel) _ _ _ _ h.onTurn a b c f d⟩
  have t := (h.side _ e d).2
  exact ⟨t.1,t.2.1,t.2.2.1⟩

theorem Nudge.get (h : Nudge u v r i) {a : Ink}
    (l : a ≠ u i) (d : a ≠ u (i + 1)) (e : a ≠ v i) : r i = a :=
  (show ∀ x y a b c : Ink, x ≠ y → a ≠ x → a ≠ y → b ≠ x → b ≠ y → c ≠ x →
    c ≠ y → a ≠ b → c ≠ b → c = a by decide +kernel) _ _ _ _ _ h.onTurn l d
      (h.start.valid _).1 (h.start.valid _).2 (h.later.valid _).1
      (h.later.valid _).2 e h.changes

theorem Locked.nudge (h : Locked u v) (c : Bend u i) : ∃ r, Nudge u v r i := by
  obtain ⟨r,l,d,s⟩ := h.switch c
  exact ⟨r,h,l,c,d,s⟩

/-- Attain every requested value over the turns, keeping an invariant P.
There is no independence assumption on the tied hats. -/
theorem Locked.command (h : Locked u v) {P : Word n → Prop} (base : P v)
    (step : ∀ {i a b}, Nudge u a b i → P a → P b)
    (x : Word n) (ok : ∀ i, Bend u i → x i ≠ u i ∧ x i ≠ u (i + 1)) :
    ∃ r, Locked u r ∧ P r ∧ ∀ i, Bend u i → r i = x i := by
  suffices all : ∀ s : Finset (Fin n),
      ∃ r, Locked u r ∧ P r ∧ ∀ i ∈ s, Bend u i → r i = x i by
    obtain ⟨r,l,t,d⟩ := all Finset.univ
    exact ⟨r,l,t,fun i => d i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨v,h,base,by simp⟩
  | @insert i s off ih =>
    obtain ⟨a,l,c,z⟩ := ih
    by_cases f : Bend u i → a i = x i
    · exact ⟨a,l,c,fun j mem =>
        (Finset.mem_insert.mp mem).elim (fun e => e.symm ▸ f) (z j)⟩
    obtain ⟨g,b⟩ := not_imp.mp f
    obtain ⟨r,nr⟩ := l.nudge g
    refine ⟨r,nr.later,step nr c,?_⟩
    intro j mem turn
    rcases Finset.mem_insert.mp mem with rfl|e
    · exact nr.get (ok _ g).1 (ok _ g).2 (Ne.symm b)
    exact (nr.fixed (fun m => off (m.symm ▸ e)) turn).trans (z j e turn)

theorem Locked.setTo (h : Locked u v) (x : Word n)
    (ok : ∀ i, Bend u i → x i ≠ u i ∧ x i ≠ u (i + 1)) :
    ∃ r, Locked u r ∧ ∀ i, Bend u i → r i = x i := by
  obtain ⟨r,l,_,d⟩ := h.command (P := fun _ => True) trivial (fun _ _ => trivial) x ok
  exact ⟨r,l,d⟩

theorem Locked.avoids (h : Locked u v) (x : Word n) :
    ∃ r, Locked u r ∧ ∀ i, Bend u i → r i ≠ x i := by
  cases h with
  | @ofField W _ H z p t no =>
    obtain ⟨q,e,ok⟩ := t.choose x
    have next : Locked (corners (q ∘ z)) (hats (q ∘ z)) :=
      .ofField (t.later e.1 e.2) fun _ f => no _ (e.1.trans f)
    rw [show corners (q ∘ z) = corners (p ∘ z) from funext e.2] at next
    exact ⟨_,next,fun k m => ok _ (mem_turns.mpr m)⟩

end
end FourColor.Augment.Local.Port.Dual.RingWalk
