import MettapediaFourColor.LocalPortOneWay

/-!
# Forcing a boundary exchange from two return pairs

Test one return of a turn, and challenge the answer with any other
turn. Each interval can be exchanged separately or together with the
other interval. All three results occur in the same exterior class.
-/
namespace FourColor.Augment.Local.Port.Dual.PlanarCuts
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

variable {k : ℕ} [NeZero k] {m : Fin k → Fin k} {a : Ink}
  {w : Word k} {t u : Fin k → F2} {i j : Fin k}

abbrev arcBit (i j : Fin k) (l : Fin k) : F2 := if between i j l then 1 else 0

theorem Diagram.arc (d : Diagram w a m) (turn : Turn w a i) :
    Selects m (arcBit i (m i)) := by
  have ne := ((d.moved i).mpr turn).symm
  have jumps (l) : changes (arcBit i (m i)) l ↔ l = i ∨ l = m i := by
    exact shore_jumps ne (t := arcBit i (m i))
      (by intro r; unfold arcBit; split <;> simp [between] <;> omega) l
  have forward (l) (e : changes (arcBit i (m i)) l) :
      m l ≠ l ∧ changes (arcBit i (m i)) (m l) := by
    rw [jumps]
    rcases (jumps _).mp e with rfl|rfl
    · exact ⟨ne.symm,.inr rfl⟩
    rw [d.inv i]
    exact ⟨ne,.inl rfl⟩
  intro l
  refine ⟨fun h => (forward l h).1,fun h => (forward l h).2,fun h => ?_⟩
  simpa only [d.inv l] using (forward (m l) h).2

theorem Selects.sum_masks (h : Selects m t) (f : Selects m u) : Selects m (t+u) := by
  intro l
  constructor
  · intro y eq
    exact (changes_add _ _ _).mp y (iff_of_false (fun g => (h l).1 g eq)
      (fun g => (f l).1 g eq))
  rw [changes_add, changes_add, (h l).2, (f l).2]

omit [NeZero k] in
theorem paint_arc (w : Word k) (a : Ink) (i j : Fin k) :
    paint w a (arcBit i j) = interval w a i j := by
  funext l
  by_cases e : (i < l ∧ l ≤ j) ∨ (j < l ∧ l ≤ i) <;> simp [paint,interval,arcBit,between,e]

namespace Measure

abbrev returns (w : Word k) (a : Ink) (i j : Fin k) :=
  bit a (w i) ≠ bit a (w j) ∧ Turn w a j

abbrev canPair (win : Word k → Prop) (w : Word k) (a : Ink) (i j : Fin k) :=
  returns w a i j ∧ ¬ win (interval w a i j) ∧
  ∀ l, l ≠ i → l ≠ j → Turn w a l →
    ∃ r, r ≠ i ∧ r ≠ j ∧ returns w a l r ∧
      (between i j l ↔ between i j r) ∧
      ¬ win (interval w a l r) ∧ ¬ win (interval (interval w a i j) a l r)

abbrev directs (win : Word k → Prop) (w : Word k) (a : Ink) (t : Fin k → F2) :=
  ∀ i, changes t i → Turn w a i ∧ ∀ j, ¬changes t j → ¬canPair win w a i j

variable {b : Measure k} {win : Word k → Prop}

theorem can (avoid : ∀ w, 0 < b.mass w → ¬win w)
    (pos : 0 < b.part a w m) (nz : a ≠ 0) (turn : Turn w a i) :
    canPair win w a i (m i) := by
  have d := b.supports pos
  have ret (x) (act : Turn w a x) : returns w a x (m x) := by
    have ne := (d.moved x).mpr act
    exact ⟨d.reversed x ne,(d.moved _).mp (by rwa [d.inv x,ne_comm])⟩
  have block (x) (act : Turn w a x) : ¬win (interval w a x (m x)) := by
    rw [← paint_arc]
    exact avoid _ (transfer pos nz (d.arc act))
  refine ⟨ret _ turn,block _ turn,fun l li lj act => ⟨m l,?_,d.inv.injective.ne li,
    ret _ act,d.nested i l ((d.moved _).mpr turn) ((d.moved _).mpr act) li.symm lj.symm,
    block _ act,?_⟩⟩
  · exact fun eq => lj (by rw [← eq, d.inv l])
  rw [← paint_arc,← paint_arc,paint_add]
  exact avoid _ (transfer pos nz ((d.arc turn).sum_masks (d.arc act)))

theorem push (avoid : ∀ w, 0 < b.mass w → ¬win w) (nz : a ≠ 0)
    (go : directs win w a t) : b.Push w a t := by
  intro m pos
  have d := b.supports pos
  have way (l) (h : changes t l) : changes t (m l) :=
    Classical.byContradiction fun no => (go _ h).2 _ no (can avoid pos nz (go _ h).1)
  exact fun l => ⟨fun h => (d.moved _).mpr (go l h).1,way l,fun h => by
    simpa only [d.inv l] using way (m l) h⟩

theorem forbid (avoid : ∀ w, 0 < b.mass w → ¬win w) (nz : a ≠ 0)
    (turn : Turn w a i) (reject : ∀ j, ¬canPair win w a i j) : ¬0 < b.mass w := by
  intro pos
  obtain ⟨m,h⟩ := positive_part pos a
  exact reject _ (can avoid h nz turn)

end Measure
end
end FourColor.Augment.Local.Port.Dual.PlanarCuts
