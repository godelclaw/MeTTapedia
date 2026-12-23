import Mettapedia.Combinatorics.WitnessRigidity.LayerTransportKernel

/-!
# A geometric progression on either side
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport ObservationLaw
open scoped Classical


def denom (n : ℕ) := 3 * (2^(n+1)-1)

theorem denom_pos (n : ℕ) : 0 < denom n := by
  have hh : 0 < 2^n := by positivity
  unfold denom
  rw [pow_succ]
  omega

theorem denom_cast (n : ℕ) : (denom n : ℝ) = 3 * (2^(n+1)-1 : ℝ) := by
  have he : 1 ≤ (2:ℕ)^(n+1) := by exact Nat.one_le_pow _ _ (by decide)
  simp [denom,Nat.cast_sub he]

theorem geometric (n : ℕ) : ∑ l : Level n, (2:ℝ)^l.val = 2^(n+1) - 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [ih,pow_succ _ (n+1)]
    ring

def ramp (n : ℕ) (b : Bool) (a : ℝ) (x : World n) :=
  if x.2.1 = b then (2:ℝ)^x.1.val * a else 0

def pop (n : ℕ) (b : Bool) := ramp n b (denom n : ℝ)⁻¹

variable {n : ℕ}

theorem ramp_sum (b : Bool) (a : ℝ) :
    (∑ x, ramp n b a x) = (denom n : ℝ) * a := by
  cases b <;> simp [ramp,Fintype.sum_prod_type,← Finset.mul_sum,← sum_mul,geometric,denom_cast] <;> ring

theorem pop_law (n : ℕ) (b : Bool) : Law (pop n b) := by
  have hn : (0:ℝ) < denom n := by exact_mod_cast denom_pos n
  exact ⟨fun z => by unfold pop ramp; split <;> positivity,
    by rw [pop,ramp_sum,mul_inv_cancel₀ hn.ne']⟩

theorem pop_pos {x : World n} {b : Bool} : 0 < pop n b x ↔ x.2.1 = b := by
  have hn : (0:ℝ) < denom n := by exact_mod_cast denom_pos n
  unfold pop ramp
  split
  · exact iff_of_true (by positivity) (by assumption)
  simp_all

theorem ramp_eq {b : Bool} {a : ℝ} (h : Law (ramp n b a)) : ramp n b a = pop n b := by
  have hn : (0:ℝ) < denom n := by exact_mod_cast denom_pos n
  have hh := h.total
  rw [ramp_sum] at hh
  have he : a = (denom n : ℝ)⁻¹ := mul_left_cancel₀ hn.ne' (hh.trans
    (mul_inv_cancel₀ hn.ne').symm)
  rw [he]; rfl

end Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
