import Mettapedia.Combinatorics.WitnessRigidity.ArrayPlaneReservoir

/-!
# Leading and lower order terms of the logarithmic family size
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayPlane
open Finset Nibble Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}

variable {d s m q w u' : ℕ} {α β γ : ℝ}


variable {i j : Fin d} {x y : Pt s} {a b : Line s d}

def penalty (d : ℕ) (η : ℝ) :=
  1 + |log ((η/8)^d)| + (2+2*d)*log 2

theorem rough_budget (d : ℕ) (hs : 0 < s) (hp : 0 ≤ η) (hq : η ≤ 1) :
    (budget d η s:ℝ) + 1 ≤ (2+2*d)*s := by
  have he : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hl : η*s + 1 ≤ 2*s := by
    linarith [mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ (s:ℝ))]
  linarith [budget_le d s hp hq,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg d)]

theorem Good.entropy [NeZero s] (g : Good s d) (hd : 0 < d) (hs : d ≤ s)
    (hp : 0 < η) (hq : η ≤ 1) {c : ℝ} (hc : Abundant d η c) (hb : 1/(s:ℝ) < c) :
    (1-η)*s*log s - penalty d η * s ≤ log (palette d η s).card := by
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hd.trans_le hs
  have h₁ := mul_le_mul_of_nonneg_right (selected_lower η s) (log_nonneg hs')
  have h₂ : (selected η s:ℝ) ≤ s := by exact_mod_cast selected_cap hp.le hq s
  have h₃ := mul_le_mul_of_nonneg_right (neg_le_abs (log ((η/8)^d)))
    (Nat.cast_nonneg (α := ℝ) (selected η s))
  have h₄ := mul_le_mul_of_nonneg_left h₂ (abs_nonneg (log ((η/8)^d)))
  have h₅ := mul_le_mul_of_nonneg_right (rough_budget d (hd.trans_le hs) hp.le hq)
    (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have h₆ := Real.log_le_sub_one_of_pos (by linarith : 0 < (s:ℝ))
  apply le_trans _ (g.log_count hd hs hp hq hc hb)
  rw [Real.log_mul (by positivity) (by positivity)]
  unfold penalty
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayPlane
