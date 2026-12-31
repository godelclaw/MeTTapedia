import MettapediaFourColor.LocalDoorHold

/-!
# An invariant of every sequence of Kempe changes

In the normal frame the lower panel handles colour 3. Either a
four-edge path through vertex 8 or the upper panel handles each of
the other two colours. The argument applies anew after every move.
-/
namespace FourColor.Augment.Local.Port.Door
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
variable {A B A' B' : Type} {D : Panel A} {E : Panel B} {w z : Field A B} {k : ℕ}
theorem normal_hold (d : Held D) (e : Held E) (h : Involution D E w z) (n : Normal w.stem) :
    Closed z := by
  obtain ⟨g,f,σ,j,m⟩ := h
  obtain ⟨x,y,l,r,s,_,u,v,opts⟩ := n
  obtain ⟨_,top,bot⟩ := g
  rw [x,y] at top
  rw [x,y,u,v] at bot
  obtain ⟨a,b,_,c,k,_,_,_,_,_,_,_,_,i,p,q,o,_,_,_,_⟩ := f.1
  have move (t : Fin 10) (a : Pair (σ 0) (w.stem t)) := pair_move j a (m.1 t)
  have f₀ := move 0 (.inl x)
  have f₁ := move 1 (.inl y)
  have f₈ := move 8 (.inl s)
  have from_top (ha : ¬ Pair (σ 0) (w.stem 2)) (hb : ¬ Pair (σ 0) (w.stem 5)) : Closed z :=
    d σ j (by grind) ha hb top f.2.1 m.2.1 f₀ f₁
  unfold Closed
  rcases (show σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 ∨ σ 0 = 3 by unfold C at *; omega) with
    no|one|two|three
  · simp [Pair,no] at f₀ f₁
    exact f₀.trans f₁.symm
  · by_cases eq : w.stem 2 = 1
    · exact four f₀ (move 2 (.inr (eq.trans one.symm))) f₈ (move 6 (.inr (r.trans one.symm)))
        f₁ a.symm i.symm o.symm k.symm
    apply from_top <;> unfold Pair <;> grind
  · by_cases eq : w.stem 5 = 2
    · exact four f₀ (move 3 (.inr (l.trans two.symm))) f₈ (move 5 (.inr (eq.trans two.symm)))
        f₁ b.symm p.symm q.symm c.symm
    apply from_top <;> unfold Pair <;> grind
  exact e σ j (by decide : (1 : C) ≠ 2) (by simp [Pair,three]) (by simp [Pair,three])
    bot f.2.2 m.2.2 f₀ f₁

structure Cap (D : Panel A) : Prop extends Mobile D where
  held : Held D

theorem pole : Cap Pole := ⟨pole_mobile,pole_held⟩
theorem band {V : Type} {G : SimpleGraph V} {s t : V} (e : Even G s t) (h : s ≠ t) :
    Cap (Band G s t) := ⟨band_mobile e h,band_held e⟩

theorem hold (d : Cap D) (e : Cap E) (h : Involution D E w z) (a : Closed w) : Closed z := by
  obtain ⟨σ,n⟩ := normalise d.stable e.stable h.1 a
  have f := h.paint d.stable e.stable σ
  unfold Closed
  apply σ.injective
  rcases n with n|n
  · exact normal_hold d.held e.held f n
  exact normal_hold e.held d.held f.mirror n

theorem permanent (d : Cap D) (e : Cap E)
    (h : Relation.ReflTransGen (Involution D E) w z) (a : Closed w) : Closed z := by
  induction h with
  | refl => exact a
  | tail _ g ih => exact hold d e g ih

/-- The same initial assignment works in both statements. -/
theorem separation (d : Cap D) (e : Cap E) (h : Valid D E w) (a : Closed w) :
    (∀ z, Relation.ReflTransGen (Involution D E) w z → Closed z) ∧ Escape D E 5 w :=
  ⟨fun _ r => permanent d e r a,escape d.toMobile e.toMobile h⟩

end FourColor.Augment.Local.Port.Door
