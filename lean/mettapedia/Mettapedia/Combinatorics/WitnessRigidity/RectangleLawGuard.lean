import Mettapedia.Combinatorics.WitnessRigidity.RectangleLawRectangles

/-!
# One certificate per public value and cut of the signatures
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open Finset JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}

noncomputable section

variable {C S : Type*} {u : X → C} {v : Y → C} {f : X → S} {g : Y → S}
variable {r : ℝ}

def forbidden (u : X → C) (v : Y → C) (f : X → S) (g : Y → S) (z : X × Y) :=
  u z.1 = v z.2 ∧ f z.1 ≠ g z.2

def Profile (p : X → ℝ) (q : Y → ℝ) (u : X → C) (v : Y → C) (f : X → S)
    (g : Y → S) (r : ℝ) :=
  ∀ c (T : S → Prop), mean p (bit fun x => u x = c ∧ T (f x)) +
    mean q (bit fun y => v y = c ∧ ¬ T (g y)) ≤ 1 + r

theorem profile_iff (hp : Law p) (hq : Law q) (hr : 0 ≤ r) :
    (∃ π, Joint p q π ∧ mean π (bit (forbidden u v f g)) ≤ r) ↔
      Profile p q u v f g r := by
  rw [rectangles_iff hp hq hr]
  constructor
  · intro h c T
    apply h
    rintro x y ⟨hx,hf⟩ ⟨hy,hg⟩
    exact ⟨hx.trans hy.symm,fun he => hg (he ▸ hf)⟩
  · intro h
    apply of_nonempty hp hq hr
    rintro A B ⟨x,hx⟩ ⟨y,hy⟩ hb
    let T (s : S) := ∃ x, A x ∧ f x = s
    apply le_trans _ (h (v y) T)
    refine add_le_add (bit_mono hp.nn ?_) (bit_mono hq.nn ?_)
    · exact fun a ha => ⟨(hb a y ha hy).1,a,ha,rfl⟩
    · intro b h
      refine ⟨(hb x b hx h).1.symm.trans (hb x y hx hy).1,?_⟩
      rintro ⟨a,ha,e⟩
      exact (hb a b ha h).2 e

theorem guard_iff (hp : Law p) (hq : Law q) :
    (∃ π, Joint p q π ∧ ∀ x y, 0 < π (x,y) → u x = v y → f x = g y) ↔
      Profile p q u v f g 0 := by
  rw [← profile_iff hp hq le_rfl]
  refine exists_congr fun π => and_congr_right fun hj => ?_
  rw [event_zero hj.nn]
  constructor
  · rintro h ⟨x,y⟩ hp ⟨he,hne⟩
    exact hne (h x y hp he)
  · intro h x y hp he
    exact not_not.mp fun hn => h (x,y) hp ⟨he,hn⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
