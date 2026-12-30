import Mettapedia.Combinatorics.WitnessRigidity.NibbleExposure

/-!
# Comparing exact avoidance with the independent survival prediction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


theorem exp_avoid_le (hx : 0 ≤ x) (y : ℝ) :
    exp (-x) - exp (-y) ≤ |x-y| := by
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x-y)) (exp_pos (-x)).le
  rw [← Real.exp_add,show x-y + -x = -y by ring] at hh
  have he := mul_le_mul_of_nonneg_right (neg_le_abs (x-y)) (exp_pos (-x)).le
  have hf := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (neg_nonpos.mpr hx))
    (abs_nonneg (x-y))
  linarith

theorem exp_avoid (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |exp (-x) - exp (-y)| ≤ |x-y| := by
  exact abs_sub_le_iff.mpr ⟨exp_avoid_le hx _,(exp_avoid_le hy _).trans_eq (abs_sub_comm ..)⟩

def decay (k : ℕ) (ε h : ℝ) := exp (-(ε*h^(k-1)))

variable [Fintype E]

def forecast (H : E → Finset V) (D ε : ℝ) (S L : Finset V) :=
  exp (-(ε/D*(exposed H L S).card)) * hit (S ⊆ L)

theorem Regular.forecast_bound (g : Regular H k D δ) (hp : 0 ≤ ε) (hh : 0 ≤ h)
    (S L : Finset V) :
    |forecast H D ε S L - decay k ε h ^ S.card * hit (S ⊆ L)| ≤
      ε/D * ((∑ v ∈ S, |deviation k D h H v L|) + (S.card:ℝ)^2*(δ*D)) := by
  have hd := g.pos
  have hn := g.nn
  by_cases hs : S ⊆ L
  · rw [forecast,hit_true hs,mul_one,mul_one,decay,← Real.exp_nat_mul,mul_neg]
    apply (exp_avoid (by positivity) (by positivity)).trans
    rw [show (S.card:ℝ)*(ε*h^(k-1)) = ε/D*(S.card*(D*h^(k-1))) by field_simp,
      ← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ε/D)]
    exact mul_le_mul_of_nonneg_left (g.exposure h L hs) (by positivity)
  rw [forecast,hit_false hs,mul_zero,mul_zero,sub_zero,abs_zero]
  exact mul_nonneg (by positivity) (add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity))

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
