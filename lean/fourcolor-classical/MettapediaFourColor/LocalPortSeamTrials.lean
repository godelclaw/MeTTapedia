import MettapediaFourColor.LocalPortSeamMark

/-!
# Two changes of corner colour

There are just two spacings. Try opposite turn hats at 00001,
and equal turn hats at 00011. In the latter spacing an additional
test with opposite hats is useful when the short tie is marked.
Only the three free hats are varied in each calculation.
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
abbrev LongTest (v : Word 5) :=
  (¬ Mark (v 0) ∧ ¬ Mark (v 1) ∧ ¬ Mark (v 2)) ∨
  (v 0 = v 4 ∧ v 1 = v 4 ∧ ¬ Mark (v 2)) ∨
  (¬ Mark (v 0) ∧ v 1 = v 3 ∧ v 2 = v 3)

theorem long_test (b : Locked (band 00001) v)
    (e : v 3 = ink 2 ∧ v 4 = ink 3 ∨ v 3 = ink 3 ∧ v 4 = ink 2) :
    LongTest v := by
  rcases e with ⟨a,d⟩|⟨a,d⟩
  · have g := b.blocks [12132,31232,13232,32132,13132]
    rw [word_eq v,a,d] at g ⊢
    exact (show ∀ x y z : Ink, let q := ![x,y,z,ink 2,ink 3]
        ¬ Tries (band 00001) q [12132,31232,13232,32132,13132] → LongTest q
        by decide +kernel) _ _ _ g
  have g := b.blocks [12123,21323,23123,12323,13123]
  rw [word_eq v,a,d] at g ⊢
  exact (show ∀ x y z : Ink, let q := ![x,y,z,ink 3,ink 2]
      ¬ Tries (band 00001) q [12123,21323,23123,12323,13123] → LongTest q
      by decide +kernel) _ _ _ g

abbrev ShortTest (v : Word 5) :=
  (¬ Mark (v 0) ∧ ¬ Mark (v 1)) ∨ (v 0 = v 2 ∧ v 1 = v 2)

theorem short_test (b : Locked (band 00011) v)
    (e : v 2 = ink 2 ∧ v 4 = ink 2 ∨ v 2 = ink 3 ∧ v 4 = ink 3) :
    ShortTest v := by
  rcases e with ⟨a,d⟩|⟨a,d⟩
  · have g := b.blocks [12303,21323,12323,21303]
    rw [word_eq v,a,d] at g ⊢
    exact (show ∀ x y z : Ink, let q := ![x,y,ink 2,z,ink 2]
        ¬ Tries (band 00011) q [12303,21323,12323,21303] → ShortTest q
        by decide +kernel) _ _ _ g
  have g := b.blocks [13202,31232,13232,31202]
  rw [word_eq v,a,d] at g ⊢
  exact (show ∀ x y z : Ink, let q := ![x,y,ink 3,z,ink 3]
      ¬ Tries (band 00011) q [13202,31232,13232,31202] → ShortTest q
      by decide +kernel) _ _ _ g

abbrev EndTest (v : Word 5) := Mark (v 3) → v 0 = v 4 ∧ v 1 = v 2

theorem ends_test (b : Locked (band 00011) v)
    (e : v 2 = ink 2 ∧ v 4 = ink 3 ∨ v 2 = ink 3 ∧ v 4 = ink 2) :
    EndTest v := by
  rcases e with ⟨a,d⟩|⟨a,d⟩
  · have g := b.blocks [12302,31302,32302]
    rw [word_eq v,a,d] at g ⊢
    exact (show ∀ x y z : Ink, let q := ![x,y,ink 2,z,ink 3]
        ¬ Tries (band 00011) q [12302,31302,32302] → EndTest q
        by decide +kernel) _ _ _ g
  have g := b.blocks [13203,21203,23203]
  rw [word_eq v,a,d] at g ⊢
  exact (show ∀ x y z : Ink, let q := ![x,y,ink 3,z,ink 2]
      ¬ Tries (band 00011) q [13203,21203,23203] → EndTest q
      by decide +kernel) _ _ _ g

end
end FourColor.Augment.Local.Port.Dual.RingWalk
