import Mettapedia.Combinatorics.WitnessRigidity.Capacity

/-!
# Third support at fixed ternary rank

Rounding the sharp gap up and requiring strict increase over the second
level already gives the exact answer. The third positive support exists
precisely when the rank is positive and the nullity is at least two.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {n r w : ℕ}

def thirdWeight (n r : ℕ) : ℕ :=
  max (nextWeight n r + 1) ((21 * 2^(n-2*r) + 15) / 16)

theorem RankWeight.third_le (h : RankWeight n r w) (hw : nextWeight n r < w) :
    thirdWeight n r ≤ w := by
  refine max_le hw ?_
  unfold nextWeight at hw
  rcases le_total n (2*r) with hn|hn
  · rw [Nat.sub_eq_zero_of_le hn,pow_zero] at *
    omega
  · have hh : RankWeight (2*r+(n-2*r)) r w := by rwa [Nat.add_sub_of_le hn]
    rcases hh.second_gap with h₀|h₀|h₀|h₀ <;> omega

theorem RankWeight.third (hr : 0 < r) (hn : r+2 ≤ n) :
    RankWeight n r (thirdWeight n r) := by
  unfold thirdWeight nextWeight
  rcases le_or_gt n (2*r) with h|h
  · have h₃ : RankWeight 3 1 3 := by
      have := RankWeight.check (by decide : 0 < 3) 1
      rw [modCheck_weight] at this
      convert this using 1
      decide
    rw [Nat.sub_eq_zero_of_le h,pow_zero]
    have he := h₃.mul (RankWeight.compact (r := r-1) (n := n-3) (by omega) (by omega))
    rw [show 3+(n-3) = n by omega,show 1+(r-1) = r by omega,mul_one] at he
    exact he
  rcases (show n = 2*r+1 ∨ n = 2*r+2 ∨ n = 2*r+3 ∨ 2*r+4 ≤ n by omega)
    with h₁|h₂|h₃|h₄
  · have he := ((RankWeight.pin 1).mul (RankWeight.pairs (r-1))).mul (RankWeight.free 2)
    rw [show 1+2*(r-1)+2 = 2*r+1 by omega,show 1+(r-1)+0 = r by omega] at he
    rw [h₁,Nat.add_sub_cancel_left]
    exact he
  · have he := RankWeight.pad_check hr (by decide : 0 < 4) (by decide : 4 ≤ 2+2) 2
    have hw : weight (modCheck 4 2) = 6 := by rw [modCheck_weight]; decide
    rw [h₂,Nat.add_sub_cancel_left]
    rwa [hw] at he
  · have he := RankWeight.pad_check hr (by decide : 0 < 5) (by decide : 5 ≤ 3+2) 0
    have hw : weight (modCheck 5 0) = 11 := by rw [modCheck_weight]; decide
    rw [h₃,Nat.add_sub_cancel_left]
    rwa [hw] at he
  · obtain ⟨u,hu⟩ : ∃ u, n = 2*r+(u+4) := ⟨n-2*r-4,by omega⟩
    have he := RankWeight.pad_check hr (by decide : 0 < 6) (by omega : 6 ≤ (u+4)+2) 1
    rw [third_attained,show u+4+2-6 = u by omega] at he
    have := Nat.two_pow_pos u
    rw [hu,Nat.add_sub_cancel_left,pow_add,show (2:ℕ)^4 = 16 from rfl,
      show max ((5*(2^u*16)+3)/4+1) ((21*(2^u*16)+15)/16) = 21*2^u by omega]
    exact he

theorem third_weight (hr : 0 < r) (hn : r+2 ≤ n) :
    IsLeast {w | RankWeight n r w ∧ nextWeight n r < w} (thirdWeight n r) :=
  ⟨⟨RankWeight.third hr hn,lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left ..)⟩,
    fun _ h => h.1.third_le h.2⟩

theorem RankWeight.nontrivial (h : RankWeight n r w) (hw : 2^(n-2*r) < w) :
    0 < r ∧ r < n := by
  obtain ⟨hr,hu⟩ := h.capacity
  constructor
  · by_contra! hz
    obtain rfl := Nat.eq_zero_of_le_zero hz
    simp [h.no_rows] at hw
  · by_contra! hn
    rw [Nat.sub_eq_zero_of_le hn,pow_zero] at hu
    have := Nat.two_pow_pos (n-2*r)
    omega

theorem RankWeight.third_possible (h : RankWeight n r w) (hw : nextWeight n r < w) :
    0 < r ∧ r+2 ≤ n := by
  have := Nat.two_pow_pos (n-2*r)
  unfold nextWeight at hw
  obtain ⟨hr,hn⟩ := h.nontrivial (by omega)
  refine ⟨hr,?_⟩
  by_contra! hn'
  have hu := h.capacity.2
  rw [show n-r = 1 by omega,pow_one] at hu
  omega

end Mettapedia.Combinatorics.WitnessRigidity
