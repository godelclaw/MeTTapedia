import Mettapedia.Combinatorics.WitnessRigidity.RectangleLawVariation

/-!
# When agreement is mandatory on matching public inputs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open Finset JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}

noncomputable section

variable {C S : Type*} {u : X → C} {v : Y → C} {f : X → S} {g : Y → S}
variable {r s : ℝ}

def Agrees (π : X × Y → ℝ) (u : X → C) (v : Y → C) (f : X → S) (g : Y → S) :=
  ∀ x y, 0 < π (x,y) → u x = v y → f x = g y

theorem agrees_iff (hj : Joint p q π) :
    Agrees π u v f g ↔ mean π (bit (inside u v (outside f g))) ≤ 0 := by
  rw [event_zero hj.nn]
  constructor
  · rintro h ⟨x,y⟩ hz ⟨he,hne⟩
    exact hne (h x y hz he)
  · intro h x y hz he
    exact not_not.mp fun hn => h (x,y) hz ⟨he,hn⟩

/-- Least public disagreement subject to the hard guard. -/
theorem hard (hp : Law p) (hq : Law q) :
    (∃ π, Joint p q π ∧ mean π (bit (outside u v)) ≤ r ∧ Agrees π u v f g) ↔
      (∀ c, pressure p q u v f g c ≤ 1) ∧
      variation p q (jointLabel u f) (jointLabel v g) ≤ r ∧
      ∀ c, discrepancy p q u v f g c ≤ r := by
  have he : (∃ π, Joint p q π ∧ mean π (bit (outside u v)) ≤ r ∧ Agrees π u v f g) ↔
      Fits p q u v (outside f g) r 0 :=
    exists_congr fun _ => and_congr_right fun hj => and_congr_right fun _ => agrees_iff hj
  rw [he,frontier hp hq le_rfl]
  simp only [add_zero,mul_zero,discrepancy_eq,sub_le_iff_le_add]
  have h := variation_le hp hq (u := u) (v := v) (f := jointLabel u f) (g := jointLabel v g)
    (fun _ _ h => congrArg Prod.fst h)
  constructor
  · rintro ⟨_,h₁,h₂,h₃⟩
    exact ⟨h₁,h₂,fun c => by linarith [h₃ c]⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨h.trans h₂,h₁,h₂,fun c => by linarith [h₃ c]⟩

theorem sure_iff (hp : Law p) (hq : Law q) :
    (∃ π, Joint p q π ∧ ∀ x y, 0 < π (x,y) → f x = g y) ↔
      ∀ i, size p f i = size q g i := by
  have he : (∃ π, Joint p q π ∧ ∀ x y, 0 < π (x,y) → f x = g y) ↔
      Cuts p q (outside f g) 0 := by
    rw [← support_iff hp hq]
    apply exists_congr
    intro π
    simp [outside,Prod.forall]
  rw [he,variation_iff hp hq]
  have hw := variation_eq hp hq f g
  constructor
  · intro h i
    by_cases hi : i ∈ symbols f g
    · have hh := single_le_sum (f := fun s => |size p f s - size q g s|)
        (fun s _ => abs_nonneg _) hi
      apply sub_eq_zero.mp
      apply abs_nonpos_iff.mp
      linarith
    · have hf (x) : f x ≠ i := fun hx => hi (mem_union_left _ (mem_image.mpr ⟨x,mem_univ _,hx⟩))
      have hg (y) : g y ≠ i := fun hy => hi (mem_union_right _ (mem_image.mpr ⟨y,mem_univ _,hy⟩))
      simp [size,mean,bit,hf,hg]
  · intro h
    simp [h] at hw
    linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
