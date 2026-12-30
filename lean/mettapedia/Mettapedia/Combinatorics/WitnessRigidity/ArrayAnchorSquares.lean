import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorAlign

/-!
# Exact integer capacities for two and three shared digits
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {h e v : ℕ}


def cut (b h : ℕ) := (h-1)*(b/3)

def marks (b e : ℕ) := b*(e-b/2)

def demand (b h e : ℕ) := (e-cut b h)^2

theorem marks_le (b e : ℕ) : marks b e ≤ e^2 := by
  unfold marks
  by_cases he : e ≤ b/2
  · simp [Nat.sub_eq_zero_of_le he]
  rcases le_or_gt b e with hh|hh
  · exact (Nat.mul_le_mul hh (Nat.sub_le ..)).trans_eq (sq e).symm
  have ha : b ≤ 2*e := by omega
  have hs : 2*(e-b/2) ≤ e := by omega
  nlinarith [Nat.mul_le_mul ha hs]

theorem pair_square (hb : b = 6*p) (he : e ≤ b) :
    demand b 2 e*b^2 + marks b e ^2 ≤ (e^2)^2 := by
  unfold demand cut marks
  have hh : 4*(e-b/2) ≤ 3*(e-(2-1)*(b/3)) := by omega
  have ht : 5*b*(e-(2-1)*(b/3)) ≤ 4*e^2 := by
    by_cases hz : e ≤ (2-1)*(b/3)
    · rw [Nat.sub_eq_zero_of_le hz]; simp
    have ha : e = (e-(2-1)*(b/3)) + 2*p := by omega
    rw [hb] at ha ⊢
    have hg := congrArg (fun z : ℕ => 30*p*z) ha
    dsimp at hg
    nlinarith [sq_nonneg ((4*(e:ℤ))-15*p)]
  have hh' := Nat.pow_le_pow_left (Nat.mul_le_mul_left b hh) 2
  have ht' := Nat.pow_le_pow_left ht 2
  linarith

theorem cube (t p : ℕ) : 6*p*t^2 ≤ (t+p)^3 := by
  rcases le_total t p with h|h
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
    linarith [Nat.zero_le (t^3),Nat.zero_le (s*t^2),Nat.zero_le (s^2*t),Nat.zero_le (s^3)]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
  linarith [Nat.zero_le (p^3),Nat.zero_le (s^3)]

theorem triple_cube (hb : b = 6*p) (e : ℕ) :
    demand b 3 e*b^4 ≤ marks b e ^3 := by
  unfold demand cut marks
  by_cases he : e ≤ (3-1)*(b/3)
  · simp [Nat.sub_eq_zero_of_le he]
  have hh : e - b/2 = e - (3-1)*(b/3) + p := by omega
  rw [hh,mul_pow]
  have h := cube (e - (3-1)*(b/3)) p
  rw [← hb] at h
  linarith [Nat.mul_le_mul_left (b^3) h]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
