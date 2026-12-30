import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderCover

/-!
# Rational upper bounds from strict potential covers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


variable {S : X → Finset K} {u : K → X → ℝ}

variable [Fintype X] [Nonempty X] [Fintype K] [Nonempty K]

theorem Cover.scaled (h : Cover R c a S u) (hc : Normal c) (ha : 0 < a) (n : ℕ) :
    a^n * cost R c n ≤ (2*(n*Fintype.card X+1)*(n+1)^Fintype.card (K × X)) *
      Fintype.card K ^ n := by
  let z := Fintype.card K ^ n
  let b := z / a^n + 1
  have ha' : a^n ≤ z := Nat.pow_le_pow_left
    ((h.1 (Classical.arbitrary X)).trans (card_le_univ _)) _
  have hb : z ≤ b * a^n := ((Nat.div_lt_iff_lt_mul (pow_pos ha n)).mp (Nat.lt_succ_self _)).le
  have he : a^n * b ≤ 2*z := by
    rw [mul_comm,show b = z/a^n + 1 from rfl,add_mul,one_mul,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) ha'
  apply (Nat.mul_le_mul_left _ (h.round hc hb)).trans
  rw [← mul_assoc,← mul_assoc]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he)).trans
  dsimp only [z]
  exact le_of_eq (by ring)

theorem Cover.rate (h : Cover R c a S u) (hc : Normal c) (ha : 0 < a)
    {r : ℝ} (hr : Rate (cost R c) r) : (a : ℝ) * r ≤ Fintype.card K := by
  let d := Fintype.card (K × X)
  let q := Fintype.card X
  apply poly (C := (2 * ((q : ℝ)+1) * 2^d)) (by positivity) (1+d)
  intro n hn
  have hl := h.scaled hc ha n
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (hr.2.1 _) (by positivity : 0 ≤ (a : ℝ)^n)).trans
  have he : 2*(n*q+1)*(n+1)^d ≤ 2*(q+1)*2^d*n^(1+d) := by
    have hh := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (show n*q+1 ≤ (q+1)*n by nlinarith))
      (Nat.pow_le_pow_left (show n+1 ≤ 2*n by omega) d)
    exact hh.trans_eq (by rw [pow_add,mul_pow]; ring)
  exact_mod_cast hl.trans (Nat.mul_le_mul_right _ he)
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
