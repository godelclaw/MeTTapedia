import MettapediaFourColor.LocalPortChallenge

/-!
# Counting switches between overlapping fans
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Slope
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts PlanarCuts.Measure
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

abbrev A : Ink := (0, 1)
abbrev B : Ink := (1, 0)
abbrev C : Ink := (1, 1)
abbrev Rim := Word 8

/-- The outside sees l, k, r, s, u, v, n, m in this order. The inside has
pentagons x, y and hexagons h, j. The two faces xyh and yhj share yh. -/
abbrev fill (w : Rim) :=
  ∃ h : Ink, h ≠ w 0 ∧ h ≠ w 1 ∧ h ≠ w 7 ∧
  ∃ j : Ink, j ≠ h ∧ j ≠ w 1 ∧ j ≠ w 2 ∧ j ≠ w 3 ∧ j ≠ w 4 ∧
  ∃ y : Ink, y ≠ h ∧ y ≠ j ∧ y ≠ w 4 ∧ y ≠ w 5 ∧
  ∃ x : Ink, x ≠ h ∧ x ≠ y ∧ x ≠ w 5 ∧ x ≠ w 6 ∧ x ≠ w 7

abbrev Avoid (b : Measure 8) := ∀ w, 0 < b.mass w → ¬fill w

variable {b : Measure 8} {w v u : Rim} {a : Ink} {m : Fin 8 → Fin 8} {t : Fin 8 → F2}

theorem shift (avoid : Avoid b) (go : directs fill w A t)
    (toWord : ∀ i, paint w A t i = v i) : b.mass w ≤ b.mass v := by
  rw [← funext toWord]
  exact (push avoid (by decide) go).mass_le (by decide)

theorem disjoint {i j k : Fin 8} {d : Fin 8 → F2} (avoid : Avoid b)
    (turn : Turn w A i) (back : Turn u A i)
    (left : ∀ r, canPair fill w A i r → r = j)
    (right : ∀ r, canPair fill u A i r → r = k)
    (diff : j ≠ k)
    (p : directs fill w A t) (q : directs fill u A d)
    (f : ∀ i, paint w A t i = v i) (g : ∀ i, paint u A d i = v i) :
    b.mass w + b.mass u ≤ b.mass v := by
  rw [← b.total w A, ← b.total u A, ← b.total v A, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  have one := (push avoid (by decide) p).part_le (by decide) n
  have two := (push avoid (by decide) q).part_le (by decide) n
  rw [funext f] at one
  rw [funext g] at two
  by_cases a : 0 < b.part A w n
  · have z : b.part A u n = 0 := Nat.eq_zero_of_not_pos fun s =>
      diff ((left _ (can avoid a (by decide) turn)).symm.trans
        (right _ (can avoid s (by decide) back)))
    rwa [z, add_zero]
  rwa [Nat.eq_zero_of_not_pos a, zero_add]


/-- Condition the switch on the return of a single boundary turn. The
other returns must preserve the selected arc and cannot cross this chord. -/
abbrev forced (w : Rim) (j : Fin 8) (t : Fin 8 → F2) :=
  ∀ l, changes t l → Turn w A l ∧
    ∀ r, ¬changes t r → (l = 7 ↔ r = j) → (l = j ↔ r = 7) →
      (l ≠ 7 → l ≠ j → (between 7 j l ↔ between 7 j r)) →
        ¬canPair fill w A l r

theorem onReturn {j : Fin 8} (avoid : Avoid b)
    (turn : Turn w A 7) (eq : m 7 = j) (go : forced w j t)
    (toWord : ∀ i, paint w A t i = v i) : b.part A w m ≤ b.part A v m := by
  subst j
  by_cases pos : 0 < b.part A w m
  · have d := b.supports pos
    have way (l) (h : changes t l) : changes t (m l) := by
      have act := (go l h).1
      by_contra fail
      exact (go _ h).2 _ fail (d.inv.injective.eq_iff.symm)
        ⟨fun p => by rw [p, d.inv], fun p => by rw [← p, d.inv]⟩
        (fun i j => d.nested 7 l ((d.moved _).mpr turn)
          ((d.moved _).mpr act) i.symm j.symm)
        (can avoid pos (by decide) act)
    have sel : Selects m t := fun l =>
      ⟨fun h => (d.moved _).mpr (go l h).1, way l, fun h => by
        simpa only [d.inv l] using way (m l) h⟩
    rw [← funext toWord]
    exact (b.equal (by decide) sel _).le
  simp [Nat.eq_zero_of_not_pos pos]

theorem returnsTo (avoid : Avoid b) (turn : Turn w A 7)
    (gate : ∀ r, canPair fill w A 7 r → r = 2 ∨ r = 6)
    (pos : 0 < b.part A w m) : m 7 = 2 ∨ m 7 = 6 :=
  gate _ (can avoid pos (by decide) turn)

theorem vanish (avoid : Avoid b) : b.mass ![0, B, 0, B, 0, B, A, B] = 0 := by
  refine Nat.eq_zero_of_not_pos (forbid (a := A) (i := 2) avoid (by decide)
    (by decide +kernel) ?_)
  decide +kernel

theorem squeeze (avoid : Avoid b) :
    b.mass ![0, B, 0, B, 0, B, A, C] + b.mass ![0, B, 0, B, A, B, 0, C] ≤
    b.mass ![0, B, 0, B, A, B, A, C] := by
  refine disjoint (i := 1) (j := 6) (k := 4)
    (t := ![0, 0, 0, 0, 1, 0, 0, 0]) (d := ![0, 0, 0, 0, 0, 0, 1, 0])
    avoid (by decide +kernel) (by decide +kernel) ?_ ?_ (by decide) ?_ ?_
    (by decide +kernel) (by decide +kernel)
  all_goals try unfold directs changes
  all_goals decide +kernel

end
end FourColor.Augment.Local.Port.Dual.Moment.Slope
