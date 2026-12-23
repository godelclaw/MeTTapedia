import Mettapedia.Combinatorics.WitnessRigidity.ObservationLawMatch

/-!
# One common part for every coarsening of the readings
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical

variable {X Y Z T : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ} {f : X → Z} {g : Y → Z}

def shared (p : X → ℝ) (q : Y → ℝ) (f : X → Z) (g : Y → Z) (x : X) :=
  p x / mass p f (f x) * min (mass p f (f x)) (mass q g (f x))

def rest (p : X → ℝ) (q : Y → ℝ) (f : X → Z) (g : Y → Z) :=
  p - shared p q f g

theorem shared_nn (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) (f : X → Z) (g : Y → Z)
    (x : X) : 0 ≤ shared p q f g x :=
  mul_nonneg (div_nonneg (hp x) (mass_nn hp _ _)) (le_min (mass_nn hp _ _) (mass_nn hq _ _))

theorem shared_le (hp : ∀ x, 0 ≤ p x) (q : Y → ℝ) (f : X → Z) (g : Y → Z) (x : X) :
    shared p q f g x ≤ p x := by
  rcases (hp x).eq_or_lt with he|he
  · simp [shared,← he]
  have hx := he.trans_le (le_mass hp f x)
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (div_nonneg (hp x) hx.le)).trans_eq
    (div_mul_cancel₀ _ hx.ne')

theorem rest_nn (hp : ∀ x, 0 ≤ p x) (q : Y → ℝ) (f : X → Z) (g : Y → Z) (x : X) :
    0 ≤ rest p q f g x := sub_nonneg.mpr (shared_le hp q f g x)

theorem shared_mass (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) (f : X → Z) (g : Y → Z) (z : Z) :
    mass (shared p q f g) f z = min (mass p f z) (mass q g z) := by
  let c := min (mass p f z) (mass q g z)
  calc
    _ = mass p f z / mass p f z * c := by
      conv => rhs; arg 1; arg 1; unfold mass
      simp only [div_eq_mul_inv,sum_mul]
      exact sum_congr rfl fun x _ => by
        by_cases he : f x = z <;> simp [he,shared,c,div_eq_mul_inv]
    _ = _ := by
      rcases (mass_nn hp f z).eq_or_lt with he|he
      · simp [← he,min_eq_left (mass_nn hq g z)]
      rw [div_self he.ne',one_mul]

theorem shared_equal (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) (f : X → Z) (g : Y → Z) :
    Equal (shared p q f g) (shared q p g f) f g := by
  intro z
  rw [shared_mass hp hq,shared_mass hq hp,min_comm]

theorem rest_separated (hp : ∀ x, 0 ≤ p x) (x : X)
    (h : 0 < rest p q f g x) : mass q g (f x) < mass p f (f x) := by
  by_contra! hle
  have hx : 0 < p x := by
    rcases (hp x).eq_or_lt with e|e
    · simp [rest,shared,← e] at h
    exact e
  have hm := hx.trans_le (le_mass hp f x)
  simp [rest,shared,min_eq_left hle,div_mul_cancel₀ _ hm.ne'] at h

end Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
