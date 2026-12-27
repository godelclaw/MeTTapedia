import Mettapedia.Combinatorics.WitnessRigidity.RectangleLawGuard

/-!
# A single sharp inequality per public class
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open Finset JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}

noncomputable section

variable {C S : Type*} {u : X → C} {v : Y → C} {f : X → S} {g : Y → S}
variable {r : ℝ}

def symbols (f : X → S) (g : Y → S) := univ.image f ∪ univ.image g

def count (p : X → ℝ) (u : X → C) (f : X → S) (c : C) (s : S) :=
  mean p (bit fun x => u x = c ∧ f x = s)

def pressure (p : X → ℝ) (q : Y → ℝ) (u : X → C) (v : Y → C)
    (f : X → S) (g : Y → S) (c : C) :=
  ∑ s ∈ symbols f g, max (count p u f c s) (count q v g c s)

theorem split (p : X → ℝ) (c : C) (T : S → Prop) {s : Finset S}
    (hs : ∀ x, f x ∈ s) :
    mean p (bit fun x => u x = c ∧ T (f x)) =
      ∑ i ∈ s, if T i then count p u f c i else 0 := by
  have he (i : S) : (if T i then count p u f c i else 0) =
      ∑ x, if T i then p x * bit (fun x => u x = c ∧ f x = i) x else 0 := by
    by_cases h : T i <;> simp [h,count,mean]
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (f x)]
  · by_cases h : T (f x) <;> simp [h,bit]
  · intro j _ hj
    simp [bit,hj.symm]
  · exact fun hn => (hn (hs x)).elim

theorem profile_sum (c : C) (T : S → Prop) :
    mean p (bit fun x => u x = c ∧ T (f x)) +
        mean q (bit fun y => v y = c ∧ ¬ T (g y)) =
      ∑ i ∈ symbols f g, if T i then count p u f c i else count q v g c i := by
  have hl (x) : f x ∈ symbols f g := mem_union_left _ (mem_image_of_mem f (mem_univ x))
  have hr (y) : g y ∈ symbols f g := mem_union_right _ (mem_image_of_mem g (mem_univ y))
  rw [split p c T hl,split q c (fun s => ¬ T s) hr,← sum_add_distrib]
  exact sum_congr rfl fun s _ => by by_cases h : T s <;> simp [h]

theorem pressure_iff :
    Profile p q u v f g r ↔ ∀ c, pressure p q u v f g c ≤ 1 + r := by
  constructor
  · intro h c
    let T := fun s => count q v g c s ≤ count p u f c s
    have hh := h c T
    rw [profile_sum] at hh
    refine le_trans (sum_le_sum ?_) hh
    intro i _
    unfold T
    split
    · next he => exact (max_eq_left he).le
    · next he => exact (max_eq_right (le_of_not_ge he)).le
  · intro h c T
    rw [profile_sum]
    apply le_trans _ (h c)
    exact sum_le_sum fun i _ => by split <;> first | exact le_max_left _ _ | exact le_max_right _ _

theorem price_iff (hp : Law p) (hq : Law q) (hr : 0 ≤ r) :
    (∃ π, Joint p q π ∧ mean π (bit (forbidden u v f g)) ≤ r) ↔
      ∀ c, pressure p q u v f g c ≤ 1 + r :=
  (profile_iff hp hq hr).trans pressure_iff

end

end Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
