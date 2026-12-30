import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesTangent

/-!
# A binomial threshold without a rounding loss
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

namespace Circle

variable {s : ℕ}


theorem adjacent (hm : k+1 ≤ m/2)
    (h : (n : ℝ) * tilt m k k ≤ 1 + (u : ℝ) * slope m k)
    (hu : u ≤ n * (k+1)) :
    n ≤ (m-1).choose k := by
  have he := mul_le_mul_of_nonneg_right
    (show (u : ℝ) ≤ n * ((k : ℝ)+1) by exact_mod_cast hu) (slope_nonneg hm)
  have hc : (n : ℝ) * price m (k+1) ≤ 1 := by
    unfold tilt at h
    unfold slope at h he
    linarith
  have hp := Nat.choose_pos (by omega : k ≤ m-1)
  rw [price,Nat.add_sub_cancel,← mul_div_assoc,mul_one,
    div_le_iff₀ (by exact_mod_cast hp),one_mul] at hc
  exact_mod_cast hc

def Admissible (m n u : ℕ) := ∃ k, k ≤ m/2 ∧ n*k ≤ u ∧ n ≤ m.choose k

variable [Fintype I] [Fintype J] {Z : I → Finset J}

theorem Short.threshold (h : Short Z) (hn : 0 < Fintype.card I)
    (hu : ∑ i, (Z i).card ≤ u) :
    Admissible (Fintype.card J) (Fintype.card I) u := by
  let m := Fintype.card J
  let n := Fintype.card I
  have hn' : 0 < n := hn
  have hp : n ≤ u := by
    have := (sum_le_sum (s := univ) fun i _ =>
      show 1 ≤ (Z i).card from h.pos i).trans hu
    simpa [n] using this
  by_cases hh : m/2 ≤ u/n
  · have hm : 2 ≤ m := by
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp hn
      have := h.half i
      have := h.pos i
      unfold m
      omega
    let _ : NeZero (Fintype.card J) := ⟨by change m ≠ 0; omega⟩
    refine ⟨m/2,le_rfl,?_,h.size_le.trans ?_⟩
    · exact (Nat.mul_le_mul_left n hh).trans (Nat.mul_div_le u n)
    change (m-1).choose (m/2-1) ≤ m.choose (m/2)
    exact (Nat.choose_le_choose _ (by omega : m-1 ≤ m)).trans
      (choose_mono_left (by omega : m/2-1 ≤ m/2) le_rfl)
  let k := u/n
  have hk : 0 < k := Nat.div_pos hp hn'
  have hm : k+1 ≤ m/2 := by unfold k; omega
  have hl : u ≤ n*(k+1) := by
    rw [mul_add,mul_one]
    have := Nat.mod_add_div u n
    have := Nat.mod_lt u hn'
    unfold k
    omega
  exact ⟨k,by change k ≤ m/2; omega,Nat.mul_div_le u n,
    (adjacent hm (h.linear hk hm hu) hl).trans (Nat.choose_le_choose _ (Nat.sub_le ..))⟩

end Circle

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
