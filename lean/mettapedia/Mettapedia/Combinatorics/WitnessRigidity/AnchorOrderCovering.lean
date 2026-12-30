import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderLoss
import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderFiber

/-!
# A finite palette bound from compatible pairs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Pairing

variable {I H P K U V W X Y : Type*} {n a b : ℕ}

variable [Fintype I] [Fintype H] [Fintype P] [Fintype K] [Fintype Y]
  {c : H × P → H × P → ℝ} {bin : H → H → P → K} {R : H × P → H × P → Prop}
  {a d : ℝ}

variable [Nonempty H]

theorem Safe.covering (h : Safe c bin) (hc : Normal c)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hk : (Fintype.card P : ℝ) * Fintype.card K ≤ a*d)
    (n : ℕ) :
    (cost R c n : ℝ) ≤ (n * (Fintype.card (H × P) : ℝ) + 1) *
      (Fintype.card H : ℝ) ^ Fintype.card P * (Fintype.card P + a + d)^n := by
  let X := Fin n → H × P
  let Y := (Fin n → Option Bool) × (P → H)
  choose r f hf using fun x : X => tagged x
  let t (x : X) : Y := (r x,f x)
  let b := n * Fintype.card (H × P) + 1
  let w (y : Y) := ∏ i, weights (Fintype.card P) a d (y.1 i)
  have he (y : Y) :
      (number (fun x z : {x // t x = y} => Dangerous R c (Fin n) x.val z.val) : ℝ)
        ≤ b * w y := by
    have hb : Fintype.card {x // t x = y} < 2 ^ b := by
      apply (Fintype.card_subtype_le _).trans_lt
      simpa only [X,Fintype.card_fun,Fintype.card_fin] using log_cost (Fintype.card (H × P)) n
    refine h.fiber (r := y.1) (f := y.2) hc Subtype.val Subtype.val_injective ?_ hb ha hd hk
    rintro ⟨x,rfl⟩
    exact hf x
  have hh : ∑ y : Y, (b:ℝ) * w y =
      (b : ℝ) * (Fintype.card H : ℝ)^Fintype.card P * (Fintype.card P + a + d)^n := by
    rw [← mul_sum,mul_assoc]
    congr 1
    unfold Y w
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Nat.cast_pow,
      ← mul_sum]
    have hp := weight_sum (Fin n) (Fintype.card P) a d
    rw [Fintype.card_fin] at hp
    exact congrArg (_ * ·) hp
  unfold cost
  apply (Nat.cast_le.mpr (partition t (Dangerous R c (Fin n)))).trans
  rw [Nat.cast_sum]
  exact (sum_le_sum (fun y _ => he y)).trans (by simpa only [b,Nat.cast_add,Nat.cast_one,
    Nat.cast_mul] using hh.le)

theorem Safe.rates (h : Safe c bin) (hc : Normal c)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hk : (Fintype.card P : ℝ) * Fintype.card K ≤ a*d)
    {r : ℝ} (hr : Rate (cost R c) r) :
    r ≤ Fintype.card P + a + d := by
  apply poly (C := ((Fintype.card (H × P) : ℝ)+1) * (Fintype.card H : ℝ)^Fintype.card P)
    (by positivity) 1
  intro n hn
  apply ((hr.2.1 _).trans (h.covering hc ha hd hk n)).trans
  rw [pow_one,mul_right_comm _ _ (n:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [add_mul,one_mul,mul_comm (n:ℝ)]
  exact add_le_add le_rfl (by exact_mod_cast hn)

theorem Safe.triple (h : Safe c bin) (hc : Normal c)
    (hk : Fintype.card K ≤ Fintype.card P) {r : ℝ} (hr : Rate (cost R c) r) :
    r ≤ 3 * Fintype.card P := by
  have hh := h.rates hc (Nat.cast_nonneg (α := ℝ) (Fintype.card P))
    (Nat.cast_nonneg (Fintype.card P))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (by positivity)) hr
  linarith

end Pairing
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
