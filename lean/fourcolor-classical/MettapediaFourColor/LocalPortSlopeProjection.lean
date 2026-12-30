import MettapediaFourColor.LocalPortSlopeSub

/-!
# One-sided growth from the two projections
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Slope
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts PlanarCuts.Measure
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

open Port.Wheel (relabel)
variable {b : Measure 8}


private theorem jTest : ∀ l v n m : Ink,
    let w : Rim := ![l, 0, A, 0, A, v, n, m]
    RimWord.Proper w → (exceptJ w 0 B C ∨ exceptJ w A B C) →
      fill w ∨
      Looks 6 w ![0, A, 0, A, 0, A, B, A] ∨
      Looks 6 w ![0, A, 0, A, 0, A, B, C] ∨
      Looks 5 w ![0, A, 0, A, 0, B, 0, C] ∨
      Looks 2 w ![0, A, B, A, B, C, 0, B] := by
  decide +kernel

private theorem hTest : ∀ r s u v n : Ink,
    let w : Rim := ![0, A, r, s, u, v, n, B]
    RimWord.Proper w → exceptH w 0 C B →
      fill w ∨
      Looks 6 w ![0, A, 0, A, 0, A, B, C] ∨
      Looks 3 w ![0, A, 0, B, 0, A, B, C] ∨
      Looks 3 w ![0, A, 0, B, A, C, A, C] ∨
      Looks 2 w ![0, A, B, 0, A, C, A, C] ∨
      Looks 2 w ![0, A, B, A, 0, A, B, C] := by
  decide +kernel

/-- The alternating tail of the second hexagon is impossible. -/
theorem noFive (colors : Invariant b) (avoid : Avoid b) : ¬Seen b 5 := by
  rintro ⟨w, x, y, h, pos, g, st⟩
  obtain ⟨a, d, e, k, s, t, l⟩ := j_normal (b.proper pos) g st
  let f := relabel (w 1) (w 2) y
  let z : Rim := ![f (w 0), 0, A, 0, A, f (w 5), f (w 6), f (w 7)]
  have eq : f ∘ w = z := by
    funext i
    fin_cases i
    exacts [rfl, a, d, e, k, rfl, rfl, rfl]
  obtain ⟨p, toJ, _⟩ := colors.transport (j := 0) (x := x) (y := y) (h := h)
    pos (w 1) (w 2) y
  rw [eq] at p toJ
  have good := toJ g
  rw [s, t] at good
  obtain ⟨i, j, k, n⟩ := collapse colors.uniform avoid
  rcases jTest _ _ _ _ (b.proper p) (by
      rcases l with m|m
      · rw [m] at good
        exact .inl good
      rw [m] at good
      exact .inr good) with r|r|r|r|r
  exacts [avoid _ p r, i.avoid colors.uniform r p, j.avoid colors.uniform r p,
    k.avoid colors.uniform r p, n.avoid colors.uniform r p]

private theorem prevents {v : Rim} {a c d : Ink} {i : Fin 20}
    (no : ¬Seen b i) (good : exceptJ v a c d)
    (pat : Six.signature (far v c d) = Six.signatures i) : Missing b v :=
  Nat.eq_zero_of_not_pos fun pos => no ⟨v, a, c, d, pos, good, pat⟩

theorem noNine (colors : Invariant b) (avoid : Avoid b)
    (n7 : ¬Seen b 7) (n10 : ¬Seen b 10) (n13 : ¬Seen b 13)
    {w : Rim} {x y j : Ink} (pos : 0 < b.mass w) (g : exceptH w x y j) :
    Six.signature (near w x y j) ≠ Six.signatures 9 := by
  intro st
  obtain ⟨a, d, e, s, t, l⟩ := h_normal (b.proper pos) g st
  let f := relabel (w 0) (w 1) j
  let z : Rim := ![0, A, f (w 2), f (w 3), f (w 4), f (w 5), f (w 6), B]
  have eq : f ∘ w = z := by
    funext i
    fin_cases i
    exacts [a, d, rfl, rfl, rfl, rfl, rfl, e]
  obtain ⟨p, _, toH⟩ := colors.transport (h := 0) (x := x) (y := y) (j := j)
    pos (w 0) (w 1) j
  rw [eq] at p toH
  have good := toH g
  rw [s, t, l] at good
  obtain ⟨i, j, k, n, o⟩ := cascade colors.uniform avoid
    (prevents (a := 0) (c := C) (d := B) n10 (by decide +kernel) rfl)
    (prevents (a := B) (c := 0) (d := C) n7 (by decide +kernel) rfl)
    (prevents (a := 0) (c := C) (d := B) n13 (by decide +kernel) rfl)
    (prevents (a := A) (c := C) (d := B) n13 (by decide +kernel) rfl)
    (prevents (a := A) (c := 0) (d := C) n10 (by decide +kernel) rfl)
  rcases hTest _ _ _ _ _ (b.proper p) good with r|r|r|r|r|r
  exacts [avoid _ p r, i.avoid colors.uniform r p, j.avoid colors.uniform r p,
    k.avoid colors.uniform r p, n.avoid colors.uniform r p, o.avoid colors.uniform r p]


end
end FourColor.Augment.Local.Port.Dual.Moment.Slope
