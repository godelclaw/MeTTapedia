import Mettapedia.Combinatorics.WitnessRigidity.IntegerThreeCorners

/-!
# Integral four-term decompositions require a multiple of four
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegerThree
open Finset Matrix
open scoped Classical

variable {T : Type*} [Fintype T] {d : ℤ} {X Y Z : Rows T}

theorem sum_corner (h : Represents d X Y Z) (s : T) :
    ∑ r, X 0 r * corner Y Z s r = d * cell Y Z 0 0 s := by
  have g (i j : F) : ∑ r, X 0 r * cell Y Z i j r = entry d 0 i j := h 0 i j
  simp only [corner,mul_add,← mul_assoc,sum_add_distrib,← sum_mul,g]
  simp [entry,show (0:F) ≠ 2 by decide,show (1:F) ≠ 2 by decide]

theorem divisible (h : Represents d X Y Z) (size : Fintype.card T ≤ 4) : (4:ℤ) ∣ d := by
  by_cases nz : d = 0
  · simp [nz]
  have l := line h nz size
  obtain ⟨s,a⟩ := anchor h l nz
  have pieces (r : T) : ∃ n : ℤ, X 0 r * corner Y Z s r = 4*n * cell Y Z 0 0 s := by
    rcases four_or_zero h l nz s r with e|e
    · exact ⟨0,by simp [e]⟩
    exact ⟨X 0 r * cell Y Z 1 2 r,by rw [e]; ring⟩
  choose n hn using pieces
  refine ⟨∑ r, n r,?_⟩
  apply mul_right_cancel₀ (a 0 0)
  rw [← sum_corner h]
  simp only [hn,← sum_mul,← mul_sum]

theorem lower (h : Represents d X Y Z) (bad : ¬ (4:ℤ) ∣ d) : 5 ≤ Fintype.card T := by
  by_contra! e
  exact bad (divisible h (by omega))

theorem even_floor (h : Represents d X Y Z) (even : d % 4 = 2) : 5 ≤ Fintype.card T :=
  lower h (by omega)

theorem weighted {c : T → ℤ}
    (h : ∀ i j k, ∑ r, c r * X i r * Y j r * Z k r = entry d i j k)
    (size : Fintype.card T ≤ 4) : (4:ℤ) ∣ d := by
  apply divisible (X := fun i r => c r * X i r) (Y := Y) (Z := Z) _ size
  intro i j k
  simpa only [mul_assoc] using h i j k

end Mettapedia.Combinatorics.WitnessRigidity.IntegerThree
