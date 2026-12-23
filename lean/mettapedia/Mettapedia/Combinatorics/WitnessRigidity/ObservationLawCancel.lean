import Mettapedia.Combinatorics.WitnessRigidity.ObservationLawPrice

/-!
# Simultaneous cancellation leaves every matched coarsening intact
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical

variable {X Y Z T : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ} {f : X → Z} {g : Y → Z}

theorem residual_equal (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) (k : Z → T)
    (h : Equal p q (k ∘ f) (k ∘ g)) :
    Equal (rest p q f g) (rest q p g f) (k ∘ f) (k ∘ g) := by
  obtain ⟨ρ,hρ,ha⟩ := (equal_iff (shared_nn hp hq f g) (shared_nn hq hp g f)).mp
    (shared_equal hp hq f g)
  intro z
  rw [rest,rest,mass_sub,mass_sub,h z,agree_equal hρ (ha.map k) z]

theorem residual_ne (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (h : Joint (rest p q f g) (rest q p g f) π) {x : X} {y : Y}
    (hxy : 0 < π (x,y)) : f x ≠ g y := by
  intro he
  have ha := rest_separated hp x (hxy.trans_le (h.le_row x y))
  have hb := rest_separated hq y (hxy.trans_le (h.le_col x y))
  rw [he] at ha
  exact ha.not_ge hb.le

theorem residual_plan (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) (k : Z → T)
    (h : Equal p q (k ∘ f) (k ∘ g)) :
    ∃ π, Joint (rest p q f g) (rest q p g f) π ∧ Agrees π (k ∘ f) (k ∘ g) :=
  (equal_iff (rest_nn hp q f g) (rest_nn hq p g f)).mp (residual_equal hp hq k h)

theorem restore {ρ : X × Y → ℝ} (h : Joint (rest p q f g) (rest q p g f) π)
    (hc : Joint (shared p q f g) (shared q p g f) ρ) : Joint p q (ρ + π) := by
  refine ⟨fun z => add_nonneg (hc.nn z) (h.nn z),?_,?_⟩
  · intro x
    simp [sum_add_distrib,h.row,hc.row,rest]
  intro y
  simp [sum_add_distrib,h.col,hc.col,rest]

theorem mean_of_support (h : Joint p q π) (w : X × Y → ℝ)
    (v : X → ℝ) (hw : ∀ x y, 0 < π (x,y) → w (x,y) = v x) :
    mean π w = mean p v := by
  rw [← h.left]
  refine sum_congr rfl ?_
  rintro ⟨x,y⟩ _
  rcases (h.nn (x,y)).eq_or_lt with he|he
  · simp [← he]
  simp [hw x y he]

end Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
