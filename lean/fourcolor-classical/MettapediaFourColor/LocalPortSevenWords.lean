import MettapediaFourColor.LocalPortHalf
import MettapediaFourColor.LocalPortSeven

/-!
# Shortest pairs of simultaneous openings on a heptagon

Suppose no reachable word misses a colour. Choose two singleton
positions with least forward distance among all reachable words.
Start the numbering at the first one and name the first three
colours 0,A,B. There are only five cases for the pair. If only
one position is available, there are five further cases.
-/
namespace FourColor.Augment.Local.Port.Dual.Seven
open Mettapedia.GraphTheory.FourColor RimWord Port.Dual.Cycle
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
set_option backward.isDefEq.respectTransparency false

abbrev near : W := ![0,A,B,C,B,C,B]
abbrev mid₁ : W := ![0,A,B,A,C,A,C]
abbrev mid₂ : W := ![0,A,B,C,A,C,A]
abbrev far₁ : W := ![0,A,B,C,A,B,A]
abbrev far₂ : W := ![0,A,B,C,B,A,B]
abbrev odd₁ : W := ![0,A,B,A,C,B,C]
abbrev odd₂ : W := ![0,A,B,C,A,B,C]
abbrev arm₁ : W := ![0,A,B,C,A,C,B]
abbrev arm₂ : W := ![0,A,B,C,B,A,C]
abbrev loop : W := ![0,A,B,C,B,C,A]

abbrev Full (w : W) := ∀ a : Ink, ∃ i, w i = a
abbrev Sole (w : W) (i : I) := ∀ j, w j = w i → j = i
abbrev same (u v : W) := ∀ i, u i = v i

abbrev layout (w : W) :=
  (Sole w 1 → same w near) ∧
  (Sole w 2 → same w mid₁ ∨ same w mid₂) ∧
  (Sole w 3 → same w far₁ ∨ same w far₂) ∧
  ((∀ j, Sole w j → j = 0) →
    same w odd₁ ∨ same w odd₂ ∨ same w arm₁ ∨ same w arm₂ ∨ same w loop)

private theorem list : ∀ a b c e : Ink, a ≠ 0 → a ≠ B → b ≠ 0 → b ≠ a →
    c ≠ 0 → c ≠ b → e ≠ 0 → e ≠ c →
    let w : W := ![0,A,B,a,b,c,e]
    Full w → layout w := by decide +kernel

theorem classify {w : W} (adj : Proper w) (all : Full w)
    (x : w 0 = 0) (y : w 1 = A) (z : w 2 = B) (s : Sole w 0) :
    layout w := by
  have eq : ![0,A,B,w 3,w 4,w 5,w 6] = w := by
    funext j
    fin_cases j
    · exact x.symm
    · exact y.symm
    · exact z.symm
    all_goals rfl
  have out (i : I) (ne : i ≠ 0) : w i ≠ 0 := fun h => ne (s i (h.trans x.symm))
  have u := list _ _ _ _ (out 3 (by decide)) ((adj 2).symm.trans_eq z)
    (out 4 (by decide)) (adj 3).symm (out 5 (by decide)) (adj 4).symm
    (out 6 (by decide)) (adj 5).symm
  dsimp only at u
  rw [eq] at u
  exact u all

theorem sole_iff {w : W} {i : I} (all : Full w) :
    freeAt w i ↔ Sole w i := by
  constructor
  · rintro ⟨a,n⟩
    obtain ⟨l,rfl⟩ := all a
    have e : l = i := Classical.byContradiction fun h => n l h rfl
    subst l
    exact fun j h => Classical.byContradiction fun g => n j g h.symm
  intro s
  exact ⟨w i,fun j h t => h (s j t.symm)⟩

end FourColor.Augment.Local.Port.Dual.Seven
