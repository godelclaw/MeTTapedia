import Mettapedia.Combinatorics.WitnessRigidity.Characteristic

/-!
# A short binomial concentration calculation

For a sequence of zeroes and ones with at most one hit in each five
consecutive positions, a Pascal average exceeds one quarter only in
the first eight rows. Before that cutoff the central coefficients give
all possibilities strictly between one quarter and one half.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Pascal

variable {s : ℕ → ℕ} {k t : ℕ}

def total (s : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,t => s t
  | n+1,t => total s n t + total s n (t+1)

def Spaced (s : ℕ → ℕ) : Prop :=
  ∀ t, s t + s (t+1) + s (t+2) + s (t+3) + s (t+4) ≤ 1

/-- All six windows matter for the two adjacent central coefficients. -/
theorem nine (h : Spaced s) (t : ℕ) : total s 9 t ≤ 127 := by
  have he : total s 9 t =
      s t + 9*s (t+1) + 36*s (t+2) + 84*s (t+3) + 126*s (t+4) +
      126*s (t+5) + 84*s (t+6) + 36*s (t+7) + 9*s (t+8) + s (t+9) := by
    simp only [total,Nat.add_assoc t,Nat.reduceAdd]
    omega
  rw [he]
  have h₀ := h t
  have h₁ := h (t+1)
  have h₂ := h (t+2)
  have h₃ := h (t+3)
  have h₄ := h (t+4)
  have h₅ := h (t+5)
  simp only [Nat.add_assoc,Nat.reduceAdd] at h₁ h₂ h₃ h₄ h₅
  omega

theorem large (h : Spaced s) (hk : 8 ≤ k) (t : ℕ) : 2 * total s (k+1) t ≤ 2^k := by
  induction k, hk using Nat.le_induction generalizing t with
  | base =>
    change 2 * total s 9 t ≤ 256
    have := nine h t
    omega
  | succ k _ ih =>
    rw [total,pow_succ]
    have := ih t
    have := ih (t+1)
    omega

/-- Number of varying coefficients and count on the active cube.
The factor of two in adjacent rows comes from an additional bit. -/
def Central (k w : ℕ) : Prop :=
  (k = 2 ∧ w = 3) ∨ (k = 3 ∧ w = 6) ∨
  (k = 4 ∧ w = 10) ∨ (k = 5 ∧ w = 20) ∨
  (k = 6 ∧ w = 35) ∨ (k = 7 ∧ w = 70)

theorem central_hit (h : Spaced s) (lo : 2^k < 2 * total s (k+1) 0)
    (hi : total s (k+1) 0 < 2^k) :
    Central k (total s (k+1) 0) ∧ 0 < s ((k+1)/2) + s ((k+2)/2) := by
  by_cases hk : 8 ≤ k
  · exact (lo.not_ge (large h hk _)).elim
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  have h₄ := h 4
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [total,Nat.reduceAdd,Nat.reducePow] at *
  all_goals norm_num [Central]
  · omega
  · omega
  · by_cases s₀ : s 1 + s 2 = 0 <;> omega
  · by_cases s₀ : s 2 = 0 <;> omega
  · by_cases s₀ : s 2 + s 3 = 0 <;> omega
  · by_cases s₀ : s 3 = 0 <;> omega
  · by_cases s₀ : s 3 + s 4 = 0 <;> omega
  · by_cases s₀ : s 4 = 0 <;> omega

theorem central (h : Spaced s) (lo : 2^k < 2 * total s (k+1) 0)
    (hi : total s (k+1) 0 < 2^k) : Central k (total s (k+1) 0) :=
  (central_hit h lo hi).1

end Pascal

end Mettapedia.Combinatorics.WitnessRigidity
