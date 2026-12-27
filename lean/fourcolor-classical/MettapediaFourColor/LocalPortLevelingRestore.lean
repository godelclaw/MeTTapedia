import MettapediaFourColor.LocalPortLevelingSuppress

/-!
# Restoring a pair while keeping every parity equation
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Leveling
open Zigzag Rails

variable {I A : Type} [DecidableEq A] {l : List I} {i j : I}
  {tag : I → A} {d : A → F2}

theorem tally_congr {f t : I → F2} (h : ∀ i ∈ l, t i = f i) (x : A) :
    tally l tag t x = tally l tag f x := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro u e
  rw [h u e]

theorem attach (p : (i :: j :: l).Nodup) {z : ℤ} (init : z = 0 ∨ z = 2)
    (x y : F2) (f : I → F2) (b : bounded l f (z + (sign x + sign y)))
    (demand : ∀ a, (if tag i = a then x else 0) +
      ((if tag j = a then y else 0) + tally l tag f a) = d a) :
    ∃ t, bounded (i :: j :: l) t z ∧ ∀ a, tally (i :: j :: l) tag t a = d a := by
  classical
  simp only [List.nodup_cons,List.mem_cons,not_or] at p
  let t (u : I) := if u = i then x else if u = j then y else f u
  have keep : ∀ u ∈ l, t u = f u := by
    intro u e
    simp [t,show u ≠ i by rintro rfl; exact p.1.2 e,
      show u ≠ j by rintro rfl; exact p.2.1 e]
  have first : t i = x := by simp [t]
  have second : t j = y := by simp [t,Ne.symm p.1.1]
  refine ⟨t,extend_bounds init ?_,fun a => ?_⟩
  · rw [first,second]
    exact bounded_congr b keep
  rw [cons,cons,first,second,tally_congr keep,demand]

theorem split_bits (a b p q : F2) (h : p + q = a + b + 1) :
    ∃ x y : F2, sign x + sign y = 0 ∧ x + p = a ∧ y + q = b :=
  (show ∀ u v r s : F2, r + s = u + v + 1 →
    ∃ x y : F2, sign x + sign y = 0 ∧ x + r = u ∧ y + s = v by decide +kernel) a b p q h

theorem same_bits (a : F2) {z : ℤ} (init : z = 0 ∨ z = 2) :
    ∃ x y : F2, x+y = a ∧ (z + (sign x + sign y) = 0 ∨ z + (sign x + sign y) = 2) := by
  rcases init with rfl|rfl
  · exact (show ∀ b : F2, ∃ x y : F2, x+y = b ∧
      (0 + (sign x + sign y) = 0 ∨ 0 + (sign x + sign y) = 2) by decide +kernel) a
  exact (show ∀ b : F2, ∃ x y : F2, x+y = b ∧
      (2 + (sign x + sign y) = 0 ∨ 2 + (sign x + sign y) = 2) by decide +kernel) a

end Leveling

end
end FourColor.Augment.Local.Port.Height
