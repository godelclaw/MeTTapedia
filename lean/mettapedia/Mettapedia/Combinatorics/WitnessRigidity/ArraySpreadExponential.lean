import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadBinomial

/-!
# An exponential bound for all short residuals
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


open Real Filter Topology
variable {x y a c α β D C : ℝ} {M N W : ℕ → ℕ} {X Y : ℕ → ℝ}


theorem overhead (hx : 1 ≤ x) (hp : 0 < p) (m d t l : ℕ) :
    (↑(p*shortBudget m d t p l) : ℝ) ≤
      exp (2*log p + d*log ((p*rate t : ℕ) : ℝ) + (l*log x + m/x)) := by
  have hr : 0 < p*rate t := by unfold rate; positivity
  have hr' : 0 < (p:ℝ) := by positivity
  rw [exp_add,exp_add,Real.exp_nat_mul,exp_log (by exact_mod_cast hr : 0 < (↑(p*rate t) : ℝ)),
    two_mul,exp_add,exp_log hr']
  unfold shortBudget
  push_cast
  calc
    _ = (p:ℝ)*p*((p:ℝ)*rate t)^d*volume m l := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (volume_exponential hx m l) (by positivity)

theorem cheap (hx : 1 ≤ x) (hn : 0 < n) (hp : 0 < p)
    (hm : (m:ℝ) ≤ C*x^2) (hd : (d:ℝ) ≤ D*x) (hl : (l:ℝ) ≤ β*x+1)
    (hs : 2*log p + D*x*log ((p*rate t : ℕ) : ℝ) +
      ((β*x+1)*log x + C*x) ≤ log n) :
    p*shortBudget m d t p l ≤ n := by
  have hr : 1 ≤ p*rate t := show 0 < p*rate t by unfold rate; positivity
  have hr' : 0 ≤ log ((p*rate t : ℕ) : ℝ) := log_nonneg (by exact_mod_cast hr)
  have he : (m:ℝ)/x ≤ C*x := by
    rw [div_le_iff₀ (by linarith : 0 < x)]
    linarith
  have hh : (↑(p*shortBudget m d t p l) : ℝ) ≤ n := by
    apply (overhead hx hp m d t l).trans
    rw [← exp_log (by positivity : 0 < (n:ℝ))]
    exact exp_le_exp.mpr ((add_le_add (add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_right hd hr'))
      (add_le_add (mul_le_mul_of_nonneg_right hl (log_nonneg hx)) he)).trans hs)
  exact_mod_cast hh

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
