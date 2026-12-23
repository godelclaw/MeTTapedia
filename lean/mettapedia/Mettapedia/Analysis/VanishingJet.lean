import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Weighted derivative bounds with an order of vanishing

At order k charge one power of a small parameter per undifferentiated
factor beyond k. The exponent is a truncated natural subtraction, so
the estimates apply also at parameter zero. Bounded contractions
preserve the sum of the vanishing orders.
-/

noncomputable section
set_option autoImplicit false
open scoped ContDiff InnerProductSpace
open Finset

namespace Mettapedia.Analysis

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

def VanishingJet (t L : ℝ) (r : ℕ) (f : E → F) (x : E) : Prop :=
  ContDiff ℝ ω f ∧ ∀ k : ℕ, ‖iteratedFDeriv ℝ k f x‖ ≤ L^k * t^(r-k)

namespace VanishingJet

variable {f : E → F} {g : E → G} {x : E} {t L M C : ℝ} {r s : ℕ}

theorem zero {k : ℕ} (h : VanishingJet 0 L r f x) (hk : k < r) :
    iteratedFDeriv ℝ k f x = 0 := by
  simpa [zero_pow (show r-k ≠ 0 by omega)] using h.2 k

theorem scaled (h : VanishingJet t (C*t) r f x) (ht : 0 ≤ t) (ht' : t ≤ 1) (hc : 0 ≤ C)
    (k : ℕ) : ‖iteratedFDeriv ℝ k f x‖ ≤ C^k * t^r := by
  refine (h.2 k).trans ?_
  rw [mul_pow,mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht ht' (by omega)) (by positivity)

theorem mono (h : VanishingJet t L r f x) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hl : 0 ≤ L) (hm : L ≤ M) (hs : s ≤ r) : VanishingJet t M s f x :=
  ⟨h.1,fun k => (h.2 k).trans (mul_le_mul (pow_le_pow_left₀ hl hm k)
    (pow_le_pow_of_le_one ht ht' (by omega)) (by positivity) (pow_nonneg (hl.trans hm) _))⟩

theorem pair (hf : VanishingJet t L r f x) (hg : VanishingJet t M s g x)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hl : 0 ≤ L) (hm : 0 ≤ M)
    (B : F →L[ℝ] G →L[ℝ] H) (hB : ‖B‖ ≤ 1) :
    VanishingJet t (L+M) (r+s) (fun y => B (f y) (g y)) x := by
  refine ⟨(B.contDiff.comp hf.1).clm_apply hg.1,fun k => ?_⟩
  apply (B.norm_iteratedFDeriv_le_of_bilinear hf.1 hg.1 x (by simp : (k : ℕ∞ω) ≤ ω)).trans
  apply le_trans (mul_le_of_le_one_left (by positivity) hB)
  rw [add_pow,sum_mul]
  apply sum_le_sum
  intro i hi
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hf.2 i) (by positivity)) (hg.2 (k-i))
    (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = L^i * M^(k-i) * k.choose i * t^(r-i+(s-(k-i))) := by rw [pow_add]; ring
    _ ≤ _ := by
      have := mem_range.mp hi
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht ht' (by omega)) (by positivity)

theorem combo {g : E → F} (hf : VanishingJet t L r f x) (hg : VanishingJet t L r g x)
    {a b : ℝ} (h : ‖a‖ + ‖b‖ ≤ 1) :
    VanishingJet t L r (fun y => a • f y + b • g y) x := by
  refine ⟨(contDiff_const.smul hf.1).add (contDiff_const.smul hg.1),fun k => ?_⟩
  have hh : ContDiff ℝ k f := hf.1.of_le (by simp)
  have he : ContDiff ℝ k g := hg.1.of_le (by simp)
  have ha : ContDiff ℝ k (a • f) := contDiff_const.smul hh
  have hb : ContDiff ℝ k (b • g) := contDiff_const.smul he
  change ‖iteratedFDeriv ℝ k (a • f + b • g) x‖ ≤ _
  rw [iteratedFDeriv_add_apply ha.contDiffAt hb.contDiffAt,
    iteratedFDeriv_const_smul_apply hh.contDiffAt,iteratedFDeriv_const_smul_apply he.contDiffAt]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (hf.2 k) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hg.2 k) (norm_nonneg _)))
  rw [← add_mul]
  exact mul_le_of_le_one_left ((norm_nonneg _).trans (hf.2 k)) h

theorem contract (hf : VanishingJet t L r f x) {a : ℝ} (ha : ‖a‖ ≤ 1) :
    VanishingJet t L r (fun y => a • f y) x := by
  simpa using hf.combo hf (a := a) (b := 0) (by simpa)

theorem norm_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v : E → V} (hv : VanishingJet t L r v x) (ht : 0 ≤ t) (ht' : t ≤ 1) (hl : 0 ≤ L) :
    VanishingJet t (2*L) (2*r) (fun y => ‖v y‖^2) x := by
  rw [two_mul,two_mul,show (fun y => ‖v y‖^2) = (fun y => innerSL ℝ (v y) (v y)) from
    funext fun _ => (real_inner_self_eq_norm_sq _).symm]
  exact hv.pair hv ht ht' hl hl (innerSL ℝ) (norm_innerSL_le ℝ)

theorem mul {u v : E → ℝ} (hu : VanishingJet t L r u x) (hv : VanishingJet t M s v x)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hl : 0 ≤ L) (hm : 0 ≤ M) :
    VanishingJet t (L+M) (r+s) (fun y => u y * v y) x :=
  hu.pair hv ht ht' hl hm _ (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)

theorem pow {u : E → ℝ} (hu : VanishingJet t L r u x)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hl : 0 ≤ L) (m : ℕ) :
    VanishingJet t (m*L) (m*r) (fun y => u y ^ m) x := by
  induction m with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    refine ⟨contDiff_const,fun k => ?_⟩
    cases k with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
  | succ m ih =>
    simpa only [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul,pow_succ] using
      ih.mul hu ht ht' (by positivity) hl

end VanishingJet
end Mettapedia.Analysis
