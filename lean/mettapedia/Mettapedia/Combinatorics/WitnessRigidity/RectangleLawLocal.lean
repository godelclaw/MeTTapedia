import Mettapedia.Combinatorics.WitnessRigidity.RectangleLawFour

/-!
# Eliminating the subset quantifier on signatures
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open Finset JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}

noncomputable section

variable {C S : Type*} {u : X → C} {v : Y → C} {f : X → S} {g : Y → S}
variable {r s : ℝ}

theorem classes_iff (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) :
    Cuts p q (outside f g) r ↔
      ∀ T : S → Prop, mean p (bit fun x => T (f x)) - mean q (bit fun y => T (g y)) ≤ r := by
  constructor
  · intro h T
    exact h _ _ (fun x y hx hy he => hy (show T (g y) from he ▸ hx))
  · intro h A B he
    let T (s : S) := ∃ x, A x ∧ f x = s
    apply le_trans _ (h T)
    refine sub_le_sub (bit_mono hp ?_) (bit_mono hq ?_)
    · exact fun x hx => ⟨x,hx,rfl⟩
    · rintro y ⟨x,hx,hs⟩
      exact not_not.mp fun hy => he x y hx hy hs

theorem part_nonneg (hp : Law p) (u : X → C) (c : C) (x : X) : 0 ≤ part p u c x := by
  unfold part
  split
  · exact hp.nn x
  · exact le_rfl

theorem local_sum (c : C) (T : S → Prop) :
    mean (part p u c) (bit fun x => T (f x)) -
        mean (part q v c) (bit fun y => T (g y)) + size q v c =
      ∑ i ∈ symbols f g, if T i then count p u f c i else count q v g c i := by
  rw [← profile_sum]
  have hl : mean (part p u c) (bit fun x => T (f x)) =
      mean p (bit fun x => u x = c ∧ T (f x)) := by
    exact sum_congr rfl fun x _ => by by_cases h : u x = c <;> simp [part,bit,h]
  rw [hl,sub_add_eq_add_sub,add_sub_assoc]
  congr 1
  simp only [size,mean,← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by
    by_cases h : v y = c <;> by_cases ht : T (g y) <;> simp [part,bit,h,ht]

theorem local_iff (hp : Law p) (hq : Law q) (c : C) :
    Cuts (part p u c) (part q v c) (outside f g) r ↔
      pressure p q u v f g c ≤ r + size q v c := by
  rw [classes_iff (part_nonneg hp u c) (part_nonneg hq v c)]
  constructor
  · intro h
    let T := fun i => count q v g c i ≤ count p u f c i
    apply le_trans _ (add_le_add (h T) (le_refl (size q v c)))
    rw [local_sum c T]
    apply sum_le_sum
    intro i _
    unfold T
    split
    · next he => exact (max_eq_left he).le
    · next he => exact (max_eq_right (le_of_not_ge he)).le
  · intro h T
    apply le_of_add_le_add_right (a := size q v c)
    rw [local_sum c T]
    apply le_trans _ h
    exact sum_le_sum fun i _ => by split <;> first | exact le_max_left _ _ | exact le_max_right _ _

end

end Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
