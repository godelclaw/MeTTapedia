import MettapediaFourColor.LocalPortInterval

/-!
# Four choices on a heptagon

Suppose all available openings lie among three positions, including
the current opening at zero. Its colour occurs only once, so the first
three colours are distinct. After naming them there are just sixteen
proper continuations, obtained by choosing one of two colours at each
of the next four positions. In each continuation, a colour is already
free outside the three positions or can be freed in two interval moves.
-/
namespace FourColor.Augment.Local.Port.Dual.Seven
open Mettapedia.GraphTheory.FourColor RimWord
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

abbrev I := Fin 7
abbrev W := Word 7

abbrev free (i j : I) (w : W) :=
  ∃ x : Ink, x ≠ w 0 ∧ x ≠ w i ∧ x ≠ w j ∧
    ∀ r : I, w r = x → ∀ t : I, w t = x → r = t

abbrev force (P : W → Prop) (w : W) :=
  ∃ a : Ink, a ≠ 0 ∧ ∃ i : I, Turn w a i ∧
    ∀ j : I, j ≠ i → Turn w a j → P (interval w a i j)

abbrev once (i j : I) (w : W) := free i j w ∨ force (free i j) w

abbrev twice (i j : I) (w : W) := once i j w ∨ force (once i j) w

abbrev success (w : W) := ∀ i j : I, i ≠ 0 → i < j → twice i j w

abbrev A : Ink := (0,1)
abbrev B : Ink := (1,0)
abbrev C : Ink := (1,1)

set_option maxHeartbeats 2400000 in
-- Evaluate the sixteen continuations against the available second endpoints.
private theorem continuations : ∀ x y z t : Ink, x ≠ 0 → x ≠ B → y ≠ 0 → y ≠ x →
    z ≠ 0 → z ≠ y → t ≠ 0 → t ≠ z → success ![0,A,B,x,y,z,t] := by
  decide +kernel

theorem reach {w : W} (adj : Proper w) (a : w 0 = 0) (b : w 1 = A) (c : w 2 = B)
    (s : ∀ l, l ≠ 0 → w l ≠ 0) : success w := by
  have eq : ![0,A,B,w 3,w 4,w 5,w 6] = w := by
    funext l
    fin_cases l
    · exact a.symm
    · exact b.symm
    · exact c.symm
    all_goals rfl
  have t := continuations (w 3) (w 4) (w 5) (w 6) (s _ (by decide))
    ((adj 2).symm.trans_eq c) (s _ (by decide)) (adj 3).symm
    (s _ (by decide)) (adj 4).symm (s _ (by decide)) (adj 5).symm
  rw [eq] at t
  exact t

end FourColor.Augment.Local.Port.Dual.Seven
