import Mettapedia.QuantumTheory.YangMills.CenteredStarLift
import Mettapedia.QuantumTheory.YangMills.CenteredWilsonPeak

/-!
# Comparing eight normalized link densities at a common observation

The comparison uses the full normalizer even if an input mean
vanishes. Its leading price is uniform in the eight observed link
values. The logarithmic term is charged only on the numerator.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical Quaternion RealInnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.StarPaths.Lift

open CenteredConnectors CenteredWords
open WilsonPathDispersion (Letter)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates

open SU2WilsonAveragedKernel (pairing abs_pairing_le rho rho_pos)
open SU2WilsonAveragedClassical (relativeKernelCost relativeKernelCost_ge relativeKernelCost_le)
open Exterior (logarithmic peak_eq)

def charge (v : Letter → SU2) (M : Letter → ℍ) : ℝ :=
  4 * ∑ i, (‖M i‖ - pairing (v i) (M i))

def radial (a : Pattern) (R : ℝ) (i : Letter) := R • quaternion (pair a i)

theorem letter_count : Fintype.card Letter = 8 := by decide

variable {v : Letter → SU2} {M N : Letter → ℍ} {k : ℕ} {R B e : ℝ}

theorem charge_nn (v : Letter → SU2) (M : Letter → ℍ) : 0 ≤ charge v M :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ =>
    sub_nonneg.mpr (abs_le.mp (abs_pairing_le _ _)).2)

theorem charge_le (v : Letter → SU2) (h : ∀ i, ‖M i - N i‖ ≤ e) :
    charge v M ≤ charge v N + 64*e := by
  have hh (i : Letter) : ‖M i‖ - pairing (v i) (M i) ≤
      ‖N i‖ - pairing (v i) (N i) + 2*e := by
    have hu := abs_le.mp ((abs_pairing_le (v i) (M i - N i)).trans (h i))
    have ht := abs_le.mp ((abs_norm_sub_norm_le (M i) (N i)).trans (h i))
    simp only [pairing,inner_sub_right] at hu ⊢
    linarith
  have he := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [sum_add_distrib,sum_const,card_univ,letter_count,nsmul_eq_mul] at he
  push_cast at he
  unfold charge
  linarith

theorem charge_radial (v : Letter → SU2) (a : Pattern) (h : 0 ≤ R) :
    charge v (radial a R) = 4*R*(8-score v a) := by
  simp only [charge,radial,norm_smul,Real.norm_eq_abs,abs_of_nonneg h,
    norm_quaternion,mul_one,pairing,real_inner_smul_right,sum_sub_distrib,
    sum_const,card_univ,letter_count,nsmul_eq_mul,← mul_sum,score,Nat.cast_ofNat]
  ring

theorem compare_aligned (hk : 1 ≤ k) {a : Pattern} (ha : spread v / 2 ≤ score v a)
    (u : Pattern) :
    charge v (radial a (liftRadius k)) ≤
      charge v (radial u (amp k)⁻¹) + 16 * liftRadius k := by
  have he := score_le v u
  have ht := (spread_bounds v).2
  rw [charge_radial _ _ (radius_pos k).le,charge_radial _ _ (inv_pos.mpr (amp_pos k)).le]
  nlinarith only [mul_le_mul_of_nonneg_left ha (radius_pos k).le,
    mul_le_mul_of_nonneg_left he (inv_pos.mpr (amp_pos k)).le,
    mul_le_mul_of_nonneg_right (radius_le hk).2 (sub_nonneg.mpr ht)]

theorem compare_any (k : ℕ) {a : Pattern} (ha : spread v / 2 ≤ score v a) :
    charge v (radial a (liftRadius k)) ≤ 32 * liftRadius k := by
  rw [charge_radial _ _ (radius_pos k).le]
  have hh : 0 ≤ score v a := by linarith [(spread_bounds v).1]
  nlinarith [mul_nonneg (radius_pos k).le hh]

def penalty (B : ℝ) := 8 * (2+3/2*Real.log (1+4*B))

def density (B S : ℝ) (v : Letter → SU2) (M : Letter → ℍ) :=
  Real.exp (-B*S) * ∏ l, rho (4*B) (M l) (v l)

theorem density_pos (B S : ℝ) (v : Letter → SU2) (M : Letter → ℍ) : 0 < density B S v M :=
  mul_pos (Real.exp_pos _) (prod_pos fun _ _ => rho_pos ..)

theorem log_density (B S : ℝ) (v : Letter → SU2) (M : Letter → ℍ) :
    Real.log (density B S v M) = -B*S + ∑ l, Real.log (rho (4*B) (M l) (v l)) := by
  rw [density,Real.log_mul (Real.exp_pos _).ne' (prod_pos fun _ _ => rho_pos ..).ne',
    Real.log_exp,Real.log_prod (fun _ _ => (rho_pos ..).ne')]


/-- Both densities include the Haar normalizers and the local Wilson factor.
A bound on the denominator mean lengths is unnecessary. -/
theorem density_compare (hb : 0 ≤ B) (hm : ∀ l, ‖M l‖ ≤ 1) {S T g : ℝ}
    (hg : g ≤ S + charge v M - (T + charge v N)) :
    density B S v M ≤ Real.exp (penalty B - B*g) * density B T v N := by
  have ht : 0 ≤ 4*B := by positivity
  have hh (l : Letter) :
      Real.log (rho (4*B) (M l) (v l)) - Real.log (rho (4*B) (N l) (v l)) ≤
        (2+3/2*Real.log (1+4*B)) - 4*B*(‖M l‖-pairing (v l) (M l)) +
          4*B*(‖N l‖-pairing (v l) (N l)) := by
    have hu := relativeKernelCost_ge ht (hm l) (v l)
    have hl := relativeKernelCost_le ht (N l) (v l)
    unfold relativeKernelCost at hu hl
    linarith only [hu,hl,logarithmic ht]
  have hi := sum_le_sum (s := univ) (fun l _ => hh l)
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,letter_count,
    nsmul_eq_mul,← mul_sum,← mul_sum] at hi
  push_cast at hi
  rw [← Real.log_le_log_iff (density_pos ..) (mul_pos (Real.exp_pos _) (density_pos ..)),
    Real.log_mul (Real.exp_pos _).ne' (density_pos ..).ne',Real.log_exp,log_density,log_density]
  unfold penalty
  unfold charge at hg
  linarith only [hi,mul_le_mul_of_nonneg_left hg hb]

variable {u a : Pattern} {S T e' ε : ℝ}

theorem aligned (hk : 1 ≤ k) (hb : 0 ≤ B) (ha : spread v / 2 ≤ score v a)
    (hm : ∀ l, ‖M l‖ ≤ 1)
    (hu : ∀ l, ‖radial u (amp k)⁻¹ l - M l‖ ≤ e)
    (ht : ∀ l, ‖N l - radial a (liftRadius k) l‖ ≤ e')
    (hs : 24-liftEnergy-ε ≤ S-T) :
    density B S v M ≤ Real.exp (penalty B -
      B*(24-(liftEnergy+16*liftRadius k)-ε-64*(e+e'))) * density B T v N := by
  apply density_compare hb hm
  linarith only [charge_le v hu,charge_le v ht,compare_aligned hk ha u,hs]

theorem arbitrary (k : ℕ) (hb : 0 ≤ B) (ha : spread v / 2 ≤ score v a)
    (hm : ∀ l, ‖M l‖ ≤ 1)
    (ht : ∀ l, ‖N l - radial a (liftRadius k) l‖ ≤ e')
    (hs : ε-liftEnergy ≤ S-T) :
    density B S v M ≤ Real.exp (penalty B -
      B*(ε-(liftEnergy+32*liftRadius k)-64*e')) * density B T v N := by
  apply density_compare hb hm
  linarith only [charge_nn v M,charge_le v ht,compare_any k ha,hs]

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.StarPaths.Lift
