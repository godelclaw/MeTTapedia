import Mettapedia.Combinatorics.WitnessRigidity.JointTestConditional

/-!
# Reading a joint observation

The label type need not be finite for a single observation or any
of its coarsenings. Only the underlying populations are finite.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical

variable {X Y Z T : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ} {f : X → Z} {g : Y → Z}

def mass (p : X → ℝ) (f : X → Z) (z : Z) :=
  ∑ x, if f x = z then p x else 0

def Equal (p : X → ℝ) (q : Y → ℝ) (f : X → Z) (g : Y → Z) :=
  ∀ z, mass p f z = mass q g z

def Agrees (π : X × Y → ℝ) (f : X → Z) (g : Y → Z) :=
  ∀ x y, 0 < π (x,y) → f x = g y

theorem mass_event (p : X → ℝ) (f : X → Z) (z : Z) :
    mass p f z = mean p (bit fun x => f x = z) := by
  simp [mass,mean,bit,mul_ite]

theorem mass_nn (hp : ∀ x, 0 ≤ p x) (f : X → Z) (z : Z) :
    0 ≤ mass p f z := by
  rw [mass_event]
  exact bit_nonneg hp _

theorem le_mass (hp : ∀ x, 0 ≤ p x) (f : X → Z) (x : X) : p x ≤ mass p f (f x) := by
  have hn (i : X) : 0 ≤ if f i = f x then p i else 0 := by split <;> simp [hp]
  simpa only [mass,ite_true,eq_self] using
    (single_le_sum (f := fun i => if f i = f x then p i else 0)
      (fun i _ => hn i) (mem_univ x))

theorem mass_sub (p r : X → ℝ) (f : X → Z) (z : Z) :
    mass (p-r) f z = mass p f z - mass r f z := by
  simp only [mass,← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by by_cases h : f x = z <;> simp [h]

theorem joint_left_mass (h : Joint p q π) (f : X → Z) (z : Z) :
    mass p f z = mass π (fun e => f e.1) z := by
  rw [mass_event,mass_event,← h.left]
  rfl

theorem joint_right_mass (h : Joint p q π) (g : Y → Z) (z : Z) :
    mass q g z = mass π (fun e => g e.2) z := by
  rw [mass_event,mass_event,← h.right]
  rfl

theorem agree_equal (h : Joint p q π) (ha : Agrees π f g) : Equal p q f g := by
  intro z
  rw [joint_left_mass h,joint_right_mass h]
  refine sum_congr rfl ?_
  rintro ⟨x,y⟩ _
  rcases (h.nn (x,y)).eq_or_lt with he|he
  · simp [← he]
  simp [ha x y he]

omit [Fintype X] [Fintype Y] in
theorem Agrees.map (h : Agrees π f g) (k : Z → T) : Agrees π (k ∘ f) (k ∘ g) :=
  fun x y hxy => congrArg k (h x y hxy)

end Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
