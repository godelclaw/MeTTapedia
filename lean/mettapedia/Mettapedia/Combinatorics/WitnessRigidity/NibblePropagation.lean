import Mettapedia.Combinatorics.WitnessRigidity.NibbleForecast

/-!
# One survival update with an explicit error independent of the number of vertices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


variable [Fintype E] [Fintype X]


def loss (k : ℕ) (δ ρ : ℝ) :=
  (level k:ℝ)*√(3*ρ+k*δ) + (level k:ℝ)^2*δ

omit [Fintype E] [Fintype X] in
theorem decay_mem (k : ℕ) (he : 0 ≤ ε) (hh : 0 ≤ h) :
    0 ≤ decay k ε h ∧ decay k ε h ≤ 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩

theorem Accurate.forecast_error (r : Accurate μ F k h ρ) (g : Regular H k D δ)
    (hp : 0 ≤ ε) (hs : S.card ≤ level k) :
    |mean μ (fun i => forecast H D ε S (F i)) -
      decay k ε h ^ S.card * survive μ F S| ≤ ε * loss k δ ρ := by
  have hd := g.pos
  have hn := g.nn
  have hr := r.nn
  rw [survive,← mean_smul,← mean_sub]
  apply (abs_mean r.dist _).trans
  apply (mean_mono r.dist (fun i => g.forecast_bound hp r.lo S (F i))).trans
  rw [mean_smul,mean_add,mean_const r.dist,mean_sum]
  have h₁ := sum_le_sum (s := S) fun v _ => r.deviation_le g v
  rw [sum_const,nsmul_eq_mul] at h₁
  apply (mul_le_mul_of_nonneg_left (add_le_add_left h₁ _) (by positivity : 0 ≤ ε/D)).trans
  have h₂ : (S.card:ℝ) ≤ level k := by exact_mod_cast hs
  calc
    _ = ε * (S.card * √(3*ρ+k*δ) + (S.card:ℝ)^2*δ) := by field_simp
    _ ≤ _ := by unfold loss; gcongr

theorem Accurate.propagate (r : Accurate μ F k h ρ) (g : Regular H k D δ)
    (hp : 0 ≤ ε) (hs : S.card ≤ level k) :
    |mean μ (fun i => forecast H D ε S (F i)) -
      (h * decay k ε h) ^ S.card| ≤ ρ + ε * loss k δ ρ := by
  have he := r.forecast_error g hp hs
  have hh := pow_nonneg (decay_mem k hp r.lo).1 S.card
  have ht := pow_le_one₀ (decay_mem k hp r.lo).1 (decay_mem k hp r.lo).2 (n := S.card)
  have hc := mul_le_mul_of_nonneg_left (r.err S hs) hh
  have hm := mul_le_mul_of_nonneg_right ht r.nn
  rw [← abs_of_nonneg hh,← abs_mul,mul_sub,abs_of_nonneg hh] at hc
  rw [mul_pow,mul_comm (h^S.card)]
  apply (abs_sub_le _ (decay k ε h ^ S.card * survive μ F S) _).trans
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
