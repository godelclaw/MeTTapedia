import Mettapedia.Combinatorics.WitnessRigidity.RectangleLawFlux

/-!
# Equivalent inequalities on pairs of subsets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open Finset JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}

noncomputable section

variable {bad : X × Y → Prop} {r c : ℝ}

theorem complement (hp : Law p) (A : X → Prop) :
    mean p (bit fun x => ¬ A x) = 1 - mean p (bit A) := by
  have he : (bit fun x => ¬ A x) = (fun _ => 1) - bit A := by
    funext x
    by_cases h : A x <;> simp [bit,h]
  rw [he,mean_sub,mean_const hp]

theorem at_most_one (hp : Law p) (A : X → Prop) : mean p (bit A) ≤ 1 :=
  sub_nonneg.mp ((complement hp A) ▸ bit_nonneg hp.nn (fun x => ¬ A x))

theorem absent (A : X → Prop) (h : ¬∃ x, A x) : mean p (bit A) = 0 := by
  have hh (x : X) : ¬ A x := fun hx => h ⟨x,hx⟩
  simp [mean,bit,hh]

def Rectangles (p : X → ℝ) (q : Y → ℝ) (bad : X × Y → Prop) (r : ℝ) :=
  ∀ (A : X → Prop) (B : Y → Prop), (∀ x y, A x → B y → bad (x,y)) →
    mean p (bit A) + mean q (bit B) ≤ 1 + r

theorem rectangles_iff (hp : Law p) (hq : Law q) (hr : 0 ≤ r) :
    (∃ π, Joint p q π ∧ mean π (bit bad) ≤ r) ↔ Rectangles p q bad r := by
  rw [flux_iff hp hq hr]
  constructor
  · intro h A B hbad
    have hh := h A (fun y => ¬ B y) (fun x y hx hy => hbad x y hx (not_not.mp hy))
    rw [complement hq] at hh
    linarith
  · intro h A B hbad
    have hh := h A (fun y => ¬ B y) hbad
    rw [complement hq] at hh
    linarith

theorem of_nonempty (hp : Law p) (hq : Law q) (hr : 0 ≤ r)
    (h : ∀ (A : X → Prop) (B : Y → Prop), (∃ x, A x) → (∃ y, B y) →
      (∀ x y, A x → B y → bad (x,y)) → mean p (bit A) + mean q (bit B) ≤ 1 + r) :
    Rectangles p q bad r := by
  intro A B he
  by_cases ha : ∃ x, A x
  · by_cases hb : ∃ y, B y
    · exact h A B ha hb he
    · rw [absent _ hb,add_zero]
      exact (at_most_one hp _).trans (le_add_of_nonneg_right hr)
  · rw [absent _ ha,zero_add]
    exact (at_most_one hq _).trans (le_add_of_nonneg_right hr)

end

end Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
