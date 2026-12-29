import MettapediaFourColor.LocalPortSeamTwo

/-!
# An invariant of two-colour corners

When all corners use 0 and 1, mark the hats in colours 2 and 3.
Steering the turns preserves the marked sites. Sliding a turn even
preserves the actual values at marked sites.
-/
namespace FourColor.Augment.Local.Port.Dual.RingWalk
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Crown
variable {n : ℕ} [NeZero n] {u v r : Word n} {i j : Fin n}

abbrev Mark (a : Ink) := a = ink 2 ∨ a = ink 3
abbrev PairRow (u : Word n) := ∀ i, u i = ink 0 ∨ u i = ink 1
abbrev SameMarks (v r : Word n) := ∀ j, Mark (r j) ↔ Mark (v j)

theorem Nudge.marks (h : Nudge u v r i) (c : PairRow u) : SameMarks v r := by
  intro j
  by_cases e : r j = v j
  · rw [e]
  have ⟨_,_,f⟩ := h.colour j e
  rw [f]
  exact (show ∀ x y t : Ink, (x = ink 0 ∨ x = ink 1) → (y = ink 0 ∨ y = ink 1) →
    (Mark (t+(x+y)) ↔ Mark t) by decide +kernel) _ _ _ (c i) (c _)

theorem Locked.atTurn (b : Locked u v) (c : PairRow u) (e : Bend u i) :
    Mark (v i) :=
  (show ∀ x y t : Ink, (x = ink 0 ∨ x = ink 1) → (y = ink 0 ∨ y = ink 1) →
    x ≠ y → t ≠ x → t ≠ y → Mark t by decide +kernel) _ _ _ (c i) (c _)
    e (b.valid i).1 (b.valid i).2

theorem Locked.steer (b : Locked u v) (c : PairRow u) (x : Word n)
    (ok : ∀ i, Bend u i → x i ≠ u i ∧ x i ≠ u (i + 1)) :
    ∃ r, Locked u r ∧ SameMarks v r ∧ ∀ i, Bend u i → r i = x i :=
  b.command (P := SameMarks v) (fun _ => Iff.rfl)
    (fun h a j => (h.marks c j).trans (a j)) x ok

theorem Locked.hold (b : Locked u v) (c : PairRow u) (j : Fin n)
    (fixed : ∀ {i a d}, Nudge u a d i → SameMarks v a → d j = a j)
    (x : Word n) (ok : ∀ i, Bend u i → x i ≠ u i ∧ x i ≠ u (i + 1)) :
    ∃ r, Locked u r ∧ SameMarks v r ∧ r j = v j ∧ ∀ i, Bend u i → r i = x i := by
  obtain ⟨r,l,⟨sm,e⟩,g⟩ := b.command (P := fun r => SameMarks v r ∧ r j = v j)
    ⟨fun _ => Iff.rfl,rfl⟩ (fun h a => ⟨fun k => (h.marks c k).trans (a.1 k),
      (fixed h a.1).trans a.2⟩) x ok
  exact ⟨r,l,sm,e,g⟩

abbrev Retains (a b : Ink) := (Mark b ↔ Mark a) ∧ (Mark a → b = a)

private theorem pair_swap (a b t : Ink)
    (s : a = ink 0 ∨ a = ink 1) (e : b = ink 0 ∨ b = ink 1) :
    Retains t (Equiv.swap a b t) :=
  (show ∀ a b t : Ink, (a = ink 0 ∨ a = ink 1) → (b = ink 0 ∨ b = ink 1) →
    Retains t (Equiv.swap a b t) by decide +kernel) a b t s e

theorem slide_row {u v r : Word 5} {i j : Fin 5}
    (c : PairRow u) (s : Slide u v i j) (k : Fin 5)
    (eq : spin (moved u i j u seam) k = r ∨
      Equiv.swap (ink 0) (ink 1) ∘ spin (moved u i j u seam) k = r) :
    ∃ t, Locked r t ∧ ∀ l, Retains (v (l+k)) (t l) := by
  have b := Locked.rotate s k
  have keep (l) : Retains (v (l+k)) (spin (moved u i j v hat) k l) := by
    unfold spin moved
    split
    · exact pair_swap _ _ _ (c i) (c _)
    exact ⟨Iff.rfl,fun _ => rfl⟩
  rcases eq with e|e
  · rw [← e]
    exact ⟨_,b,keep⟩
  rw [← e]
  refine ⟨_,b.rename _ _,fun l => ?_⟩
  have g := pair_swap (ink 0) (ink 1) (spin (moved u i j v hat) k l) (.inl rfl) (.inr rfl)
  exact ⟨g.1.trans (keep l).1,fun t => (g.2 ((keep l).1.mpr t)).trans ((keep l).2 t)⟩

end
end FourColor.Augment.Local.Port.Dual.RingWalk
