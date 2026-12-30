import Mettapedia.Combinatorics.WitnessRigidity.ArrayPlaneBudget

/-!
# A lower bound on the number of point sets meeting every line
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

variable [NeZero s]


def palette (d : ℕ) (η : ℝ) (s : ℕ) [NeZero s] :=
  covers (trace (s := s) d) (budget d η s)

theorem Good.count (g : Good s d) (hd : 0 < d) (hs : d ≤ s)
    (hp : 0 < η) (hq : η ≤ 1) {c : ℝ} (hc : Abundant d η c) (hb : 1/(s:ℝ) < c) :
    (s*(η/8)^d)^selected η s / 2 ≤
      ((palette d η s).card:ℝ) * 2^budget d η s := by
  have hn : 0 < Fintype.card (Line s d) := by
    rw [line_card]
    exact Nat.mul_pos hd (hd.trans_le hs)
  have he : (d:ℝ)*selected η s ≤ (1-η)*Fintype.card (Line s d) := by
    rw [line_card,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left (selected_le hq s) (Nat.cast_nonneg d)).trans_eq
      (by ring)
  apply (hc (g.regular hd) hn hb he).trans
  have hm : selected η s + (Fintype.card (Line s d) - selected η s*d) ≤ budget d η s := by
    rw [line_card,budget,Nat.mul_sub,mul_comm (selected η s)]
  have hh : budget d η s ≤ Fintype.card (Pt s) := by
    rw [pt_card]
    exact budget_cap hd hs hp.le hq
  exact_mod_cast cover_bound (g.regular hd) hm hh

theorem Good.log_count (g : Good s d) (hd : 0 < d) (hs : d ≤ s)
    (hp : 0 < η) (hq : η ≤ 1) {c : ℝ} (hc : Abundant d η c) (hb : 1/(s:ℝ) < c) :
    (selected η s:ℝ)*log (s*(η/8)^d) - (budget d η s + 1)*log 2 ≤
      log (palette d η s).card := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hd.trans_le hs
  have hh := g.count hd hs hp hq hc hb
  have hc' : 0 < ((palette d η s).card:ℝ) :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hh) (by positivity)
  have he := log_le_log (by positivity) hh
  rw [Real.log_div (by positivity) (by norm_num),Real.log_mul (by positivity)
    (by positivity),Real.log_pow,Real.log_pow] at he
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayPlane
