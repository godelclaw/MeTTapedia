import MettapediaFourColor.LocalPortSlopeFall
import MettapediaFourColor.LocalPortSixTypes

/-!
# Two projections of the same four-centre opening
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Slope
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts PlanarCuts.Measure
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

open Port.Wheel (relabel)

abbrev far (w : Rim) (y h : Ink) : Word 6 :=
  ![y, h, w 1, w 2, w 3, w 4]

abbrev near (w : Rim) (x y j : Ink) : Word 6 :=
  ![x, y, j, w 1, w 0, w 7]

abbrev common (w : Rim) (x y : Ink) :=
  x ≠ y ∧ x ≠ w 5 ∧ x ≠ w 6 ∧ x ≠ w 7 ∧ y ≠ w 4 ∧ y ≠ w 5

/-- Assign x, y, h and leave only j unfilled. -/
abbrev exceptJ (w : Rim) (x y h : Ink) :=
  common w x y ∧ h ≠ w 0 ∧ h ≠ w 1 ∧ h ≠ w 7 ∧ x ≠ h ∧ y ≠ h

/-- Assign x, y, j and leave only h unfilled. -/
abbrev exceptH (w : Rim) (x y j : Ink) :=
  common w x y ∧ j ≠ w 1 ∧ j ≠ w 2 ∧ j ≠ w 3 ∧ j ≠ w 4 ∧ y ≠ j

variable {b : Measure 8} {w : Rim} {x y h j : Ink}

/-- A colouring of one projection can witness a pattern without
fixing anything in the other projection. -/
def Seen (b : Measure 8) (i : Fin 20) :=
  ∃ (w : Rim) (x y h : Ink), 0 < b.mass w ∧ exceptJ w x y h ∧
    Six.signature (far w y h) = Six.signatures i

private theorem names : ∀ a b c d : Ink,
    a ≠ b → a ≠ c → b ≠ c → d ≠ a → d ≠ b → d ≠ c →
    let f := relabel a b c
    f a = 0 ∧ f b = A ∧ f c = B ∧ f d = C := by decide +kernel

private theorem injects : ∀ a b c x y : Ink,
    relabel a b c x = relabel a b c y ↔ x = y := by decide +kernel

theorem j_normal (ok : RimWord.Proper w) (g : exceptJ w x y h)
    (st : Six.signature (far w y h) = Six.signatures 5) :
    let f := relabel (w 1) (w 2) y
    f (w 1) = 0 ∧ f (w 2) = A ∧ f (w 3) = 0 ∧ f (w 4) = A ∧
    f y = B ∧ f h = C ∧ (f x = 0 ∨ f x = A) := by
  have pat : ∀ a b c d e g : Ink, a ≠ b → b ≠ c → c ≠ d →
      Six.signature ![a, b, c, d, e, g] = Six.signatures 5 →
      c = e ∧ d = g ∧ c ≠ a ∧ d ≠ a ∧ b ≠ d := by decide +kernel
  obtain ⟨ce, df, ca, da, bd⟩ := pat y h (w 1) (w 2) (w 3) (w 4) g.2.2.2.2.2
    g.2.2.1 (ok 1) st
  obtain ⟨s, t, u, v⟩ := names _ _ _ _ (show w 1 ≠ w 2 from ok 1) ca da
    g.2.2.1 bd g.2.2.2.2.2.symm
  have four : ∀ a : Ink, a ≠ B → a ≠ C → a = 0 ∨ a = A := by decide +kernel
  exact ⟨s, t, ce ▸ s, df ▸ t, u, v, four _
    (by rw [← u]; exact mt (injects _ _ _ _ _).mp g.1.1)
    (by rw [← v]; exact mt (injects _ _ _ _ _).mp g.2.2.2.2.1)⟩

theorem h_normal (ok : RimWord.Proper w) (g : exceptH w x y j)
    (st : Six.signature (near w x y j) = Six.signatures 9) :
    let f := relabel (w 0) (w 1) j
    f (w 0) = 0 ∧ f (w 1) = A ∧ f (w 7) = B ∧ f x = 0 ∧ f y = C ∧ f j = B := by
  have pat : ∀ a b c d e g : Ink,
      Six.signature ![a, b, c, d, e, g] = Six.signatures 9 →
      a = e ∧ c = g ∧ b ≠ d := by decide +kernel
  obtain ⟨ax, cj, bd⟩ := pat x y j (w 1) (w 0) (w 7) st
  obtain ⟨s, t, u, v⟩ := names _ _ _ _ (show w 0 ≠ w 1 from ok 0)
    (show w 0 ≠ j by rw [cj]; exact (ok 7).symm)
    g.2.1.symm (by rw [← ax]; exact g.1.1.symm) bd g.2.2.2.2.2
  exact ⟨s, t, cj ▸ u, ax ▸ s, v, u⟩

theorem Invariant.transport (colors : Invariant b) (pos : 0 < b.mass w) (a c d : Ink) :
    let f := relabel a c d
    0 < b.mass (f ∘ w) ∧ (exceptJ w x y h → exceptJ (f ∘ w) (f x) (f y) (f h)) ∧
      (exceptH w x y j → exceptH (f ∘ w) (f x) (f y) (f j)) := by
  refine ⟨(colors _ _ _ _) ▸ pos, ?_⟩
  simp only [exceptJ, exceptH, common, Function.comp_apply, ne_eq, injects, imp_self, and_self]


end
end FourColor.Augment.Local.Port.Dual.Moment.Slope
