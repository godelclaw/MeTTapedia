import Mettapedia.Combinatorics.WitnessRigidity.ObservationLawCommon

/-!
# Total variation of the complete readings

Compare all Boolean events on the label space. A single explicit event
achieves the unmatched mass, even for an infinite label type.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical

variable {X Y Z T : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ} {f : X → Z} {g : Y → Z}

def gap (p : X → ℝ) (q : Y → ℝ) (f : X → Z) (g : Y → Z) :=
  ∑ x, rest p q f g x

def surplus (p : X → ℝ) (q : Y → ℝ) (f : X → Z) (g : Y → Z) (z : Z) :=
  mass q g z < mass p f z

theorem gap_nn (hp : ∀ x, 0 ≤ p x) (q : Y → ℝ) (f : X → Z) (g : Y → Z) :
    0 ≤ gap p q f g := sum_nonneg fun x _ => rest_nn hp q f g x

theorem equal_mean (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) (h : Equal p q f g) (a : Z → ℝ) :
    mean p (a ∘ f) = mean q (a ∘ g) := by
  obtain ⟨ρ,hρ,ha⟩ := (equal_iff hp hq).mp h
  rw [← hρ.left,← hρ.right]
  refine sum_congr rfl ?_
  rintro ⟨x,y⟩ _
  rcases (hρ.nn (x,y)).eq_or_lt with he|he
  · simp [← he]
  simp [ha x y he]

theorem cancel (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) (f : X → Z) (g : Y → Z)
    (a : Z → ℝ) :
    mean p (a ∘ f) - mean q (a ∘ g) =
      mean (rest p q f g) (a ∘ f) - mean (rest q p g f) (a ∘ g) := by
  have he := equal_mean (shared_nn hp hq f g) (shared_nn hq hp g f) (shared_equal hp hq f g) a
  simp only [mean,rest,Pi.sub_apply,sub_mul,sum_sub_distrib] at *
  linarith

theorem gap_eq (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) (f : X → Z) (g : Y → Z) :
    mean p (bit (surplus p q f g) ∘ f) - mean q (bit (surplus p q f g) ∘ g) = gap p q f g := by
  rw [cancel hp hq]
  have ha : mean (rest p q f g) (bit (surplus p q f g) ∘ f) = gap p q f g := by
    refine sum_congr rfl fun x _ => ?_
    rcases (rest_nn hp q f g x).eq_or_lt with he|he
    · simp [← he]
    simp [bit,surplus,rest_separated hp x he]
  have hb : mean (rest q p g f) (bit (surplus p q f g) ∘ g) = 0 := by
    refine sum_eq_zero fun y _ => ?_
    rcases (rest_nn hq p g f y).eq_or_lt with he|he
    · simp [← he]
    simp [bit,surplus,(rest_separated hq y he).not_gt]
  rw [ha,hb,sub_zero]

theorem event_le (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (f : X → Z) (g : Y → Z) (s : Z → Prop) :
    mean p (bit s ∘ f) - mean q (bit s ∘ g) ≤ gap p q f g := by
  rw [cancel hp hq]
  have hn : 0 ≤ mean (rest q p g f) (bit s ∘ g) := bit_nonneg (rest_nn hq p g f) (s ∘ g)
  refine (sub_le_self _ hn).trans (sum_le_sum fun x _ => ?_)
  by_cases h : s (f x)
  · simp [bit,h]
  simp [bit,h,rest_nn hp]

end Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
