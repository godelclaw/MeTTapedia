import Mettapedia.Combinatorics.WitnessRigidity.ObservationLawPush

/-!
# Two readings can agree everywhere exactly when their laws coincide
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical

variable {X Y Z T : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ} {f : X → Z} {g : Y → Z}

def matchMass (p : X → ℝ) (q : Y → ℝ) (f : X → Z) (g : Y → Z) (z : X × Y) :=
  if f z.1 = g z.2 then p z.1 * q z.2 / mass p f (f z.1) else 0

theorem Equal.symm (h : Equal p q f g) : Equal q p g f := fun z => (h z).symm

theorem match_swap (h : Equal p q f g) (x : X) (y : Y) :
    matchMass p q f g (x,y) = matchMass q p g f (y,x) := by
  by_cases he : f x = g y
  · simp [matchMass,he,h (g y),mul_comm]
  simp [matchMass,he,Ne.symm he]

theorem match_row (hp : ∀ x, 0 ≤ p x) (h : Equal p q f g) (x : X) :
    ∑ y, matchMass p q f g (x,y) = p x := by
  rcases (hp x).eq_or_lt with he|he
  · simp [matchMass,← he]
  have hx := he.trans_le (le_mass hp f x)
  calc
    _ = p x * mass q g (f x) / mass p f (f x) := by
      conv => rhs; arg 1; arg 2; unfold mass
      simp only [mul_sum,div_eq_mul_inv,sum_mul]
      exact sum_congr rfl fun y _ => by
        by_cases hy : f x = g y
        · simp [matchMass,hy,div_eq_mul_inv]
        simp [matchMass,hy,Ne.symm hy]
    _ = p x := by rw [← h _,mul_div_cancel_right₀ _ hx.ne']

theorem plan_of_equal (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) (h : Equal p q f g) :
    Joint p q (matchMass p q f g) ∧ Agrees (matchMass p q f g) f g := by
  refine ⟨⟨?_,match_row hp h,?_⟩,?_⟩
  · intro z
    unfold matchMass
    split
    · exact div_nonneg (mul_nonneg (hp _) (hq _)) (mass_nn hp _ _)
    exact le_rfl
  · intro y
    simp_rw [match_swap h]
    exact match_row hq h.symm y
  · intro x y he
    by_contra hn
    simp [matchMass,hn] at he

theorem equal_iff (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) :
    Equal p q f g ↔ ∃ π, Joint p q π ∧ Agrees π f g :=
  ⟨fun h => ⟨_,plan_of_equal hp hq h⟩,fun ⟨_,h,ha⟩ => agree_equal h ha⟩

end Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
