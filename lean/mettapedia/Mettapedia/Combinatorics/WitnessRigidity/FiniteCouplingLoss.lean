import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingCapacity

/-!
# A linear bound on the loss from missing incidences
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset Real Concentration ReadProduct
open scoped Classical BigOperators

noncomputable section

variable {p q : ℝ} {m d b : ℕ}

theorem enough_down (hp : 0 ≤ p) (hq : 0 ≤ q) (he : p+q = 1)
    (hd : q ≤ (2*q + d*p) * q^d) (hm : m ≤ d) :
    q ≤ (2*q + m*p) * q^m := by
  refine hd.trans ?_
  clear hd
  induction hm with
  | refl => exact le_rfl
  | @step n _ ih =>
    apply le_trans _ ih
    rw [Nat.cast_succ,pow_succ]
    have h : (2*q + ((n:ℝ)+1)*p)*q ≤ 2*q+n*p := by
      nlinarith only [mul_nonneg hp hq,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg p),
        congrArg (fun z => z*(2*q+n*p)) he]
    linarith only [mul_le_mul_of_nonneg_right h (pow_nonneg hq n)]

theorem bernoulli (hq : 0 ≤ q) (he : p+q = 1) (b : ℕ) :
    1-b*p ≤ q^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ,Nat.cast_succ]
    have hh := mul_le_mul_of_nonneg_right ih hq
    have hu := mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (sq_nonneg p)
    have hv : q = 1-p := by linarith
    rw [hv] at hh ⊢
    linarith

theorem lost (hp : 0 ≤ p) (hq : 0 ≤ q) (he : p+q = 1) (hd : 1 ≤ d*p)
    (ha : q^d ≤ 3/8) (hm : m+b = d) :
    d*p - 1 + 2*q^d - d*p^2*b ≤ min (m*p) (m*p-1+2*q^m) * q^b := by
  have he' : (m:ℝ)+b = d := by exact_mod_cast hm
  have hh : (m:ℝ)*p + b*p = d*p := by rw [← add_mul,he']
  have hb := bernoulli hq he b
  rw [min_mul_of_nonneg _ _ (pow_nonneg hq b)]
  apply le_min
  · have hl := mul_le_mul_of_nonneg_left hb (mul_nonneg (Nat.cast_nonneg m) hp)
    rw [← he'] at ⊢
    linarith only [ha,hl,sq_nonneg ((b:ℝ)*p-1/2)]
  rw [add_mul,mul_assoc 2,← pow_add,hm]
  have hu : (m*p-1)*q^b ≥ (m*p-1) - b*p*(d*p-1) := by
    by_cases hz : 1 ≤ m*p
    · have h₁ := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hz)
      have h₂ := mul_le_mul_of_nonneg_left (show m*p-1 ≤ d*p-1 by
        linarith only [hh,mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hp])
        (mul_nonneg (Nat.cast_nonneg b) hp)
      linarith only [h₁,h₂]
    have h₁ := mul_le_mul_of_nonpos_left
      (pow_le_one₀ hq (by linarith : q ≤ 1) (n := b)) (sub_nonpos.mpr (le_of_not_ge hz))
    have h₂ := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hp) (sub_nonneg.mpr hd)
    linarith only [h₁,h₂]
  linarith only [hu,hh]

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
