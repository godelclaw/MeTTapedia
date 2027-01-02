import Mettapedia.Combinatorics.PolymerGas.CoverTilt
import Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock

/-!
# Precision perturbations for normalized path averages

A change of precision modifies both the numerator and the Haar
normalizer. Recenter the normalizer at the actual path mean, which
may be zero. The radius in the four real components of that mean
is inversely proportional to one plus the old absolute precision.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Finset Filter Topology
open scoped Quaternion RealInnerProductSpace ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonKernelPrecisionChange

open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates SU2WilsonAveragedKernel
open Mettapedia.Analysis
open Mettapedia.Combinatorics.PolymerGas (tiltMass taylorSize_log_tilt taylorSize_neg
  taylorSize_add_le)

def law (s : ℝ) (q : ℍ) : Measure SU2 :=
  volume.withDensity fun v => ENNReal.ofReal (rho s q v)

theorem integral_law (s : ℝ) (q : ℍ) (F : SU2 → ℝ) :
    (∫ v, F v ∂law s q) = ∫ v, rho s q v * F v := by
  rw [law,integral_withDensity_eq_integral_toReal_smul (by unfold rho; fun_prop)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (rho_pos _ _ _).le,smul_eq_mul]

instance (s : ℝ) (q : ℍ) : IsProbabilityMeasure (law s q) where
  measure_univ := by
    have hc := CompactTransferGap.IntegralKernel.integrable_continuous_fun
      volume (f := rho s q) (by unfold rho; fun_prop)
    rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hc (ae_of_all _ (fun v => (rho_pos s q v).le)),
      integral_rho,ENNReal.ofReal_one]

def direct (s : ℝ) (v : SU2) (y : ℍ) := s * pairing v y
def offset (s : ℝ) (q : ℍ) (v : SU2) (y : ℍ) := direct s v (y-q)

theorem centered_mass (s u : ℝ) (q y : ℍ) :
    tiltMass (law s q) (offset s q + direct u) y = Z (s+u) y / Z s q := by
  rw [tiltMass,integral_law,show Z (s+u) y = ∫ v, weight (s+u) y v from rfl,← integral_div]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [rho,weight,ContinuousMap.coe_mk,Pi.add_apply,offset,direct,pairing,
    inner_sub_right,div_mul_eq_mul_div,← Real.exp_add]
  congr 2
  ring

theorem centered_ratio (s u : ℝ) (q y : ℍ) :
    tiltMass (law s q) (offset s q + direct u) y / tiltMass (law s q) (offset s q) y =
      Z (s+u) y / Z s y := by
  have hh : tiltMass (law s q) (offset s q) y = Z s y / Z s q := by
    simpa [show direct 0 = 0 by ext; simp [direct]] using centered_mass s 0 q y
  rw [centered_mass,hh,div_div_div_cancel_right₀ (Z_pos _ _).ne']


def linear (s : ℝ) (v : SU2) : ℍ →L[ℝ] ℝ := s • innerSL ℝ (quaternion v)

theorem linear_bound (s : ℝ) (v : SU2) : ‖linear s v‖ ≤ |s| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
  intro x
  change ‖s * pairing v x‖ ≤ _
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_pairing_le ..) (abs_nonneg _)

theorem offset_smooth (s : ℝ) (q : ℍ) (v : SU2) (n : ℕ) :
    ContDiff ℝ n (offset s q v) := by
  change ContDiff ℝ n (fun y => linear s v (y-q))
  exact (linear s v).contDiff.comp (contDiff_id.sub contDiff_const)

theorem offset_fderiv (s : ℝ) (q : ℍ) (v : SU2) :
    fderiv ℝ (offset s q v) = fun _ => linear s v := by
  have he : offset s q v = fun y => linear s v y - linear s v q := by
    funext y
    rw [← map_sub]; rfl
  funext y
  rw [he,fderiv_sub_const,(linear s v).fderiv]

theorem offset_size (s : ℝ) (q : ℍ) (v : SU2) (n : ℕ) {R : ℝ} (hR : 0 ≤ R) (y : ℍ) :
    taylorSize n R (offset s q v) y ≤ |s| * (‖y-q‖ + R) := by
  have hz (k : ℕ) : iteratedFDeriv ℝ (k+1+1) (offset s q v) y = 0 := by
    ext z
    rw [iteratedFDeriv_succ_apply_right,offset_fderiv,iteratedFDeriv_succ_const]
    rfl
  have hv : ‖offset s q v y‖ ≤ |s| * ‖y-q‖ :=
    (linear s v).le_of_opNorm_le (linear_bound s v) (y-q)
  unfold taylorSize taylorCost
  rw [sum_range_succ']
  cases n with
  | zero =>
    simp only [range_zero,sum_empty,zero_add,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,
      one_mul,norm_iteratedFDeriv_zero]
    exact hv.trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
  | succ n =>
    rw [sum_range_succ']
    simp only [hz,norm_zero,mul_zero,sum_const_zero,zero_add,
      pow_one,pow_zero,Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,div_one,one_mul,
      norm_iteratedFDeriv_zero]
    have h1 : ‖iteratedFDeriv ℝ (0+1) (offset s q v) y‖ = ‖linear s v‖ :=
      (norm_iteratedFDeriv_one (𝕜 := ℝ) (x := y) _).trans (by rw [offset_fderiv])
    rw [h1]
    linarith [mul_le_mul_of_nonneg_left (linear_bound s v) hR]


theorem direct_smooth (s : ℝ) (v : SU2) (n : ℕ) :
    ContDiff ℝ n (direct s v) := (linear s v).contDiff

theorem direct_size (s : ℝ) (v : SU2) (n : ℕ) {R : ℝ} (hR : 0 ≤ R) (y : ℍ) :
    taylorSize n R (direct s v) y ≤ |s| * (‖y‖ + R) := by
  simpa [show offset s 0 v = direct s v by ext; simp [offset]] using
    offset_size s 0 v n hR y

def radius (s : ℝ) := 1 / (32 * (1 + |s|))

theorem radius_pos (s : ℝ) : 0 < radius s := by unfold radius; positivity

theorem radius_small (s : ℝ) : 2 * radius s ≤ 1/2 := by
  unfold radius
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [abs_nonneg s]

def correction (s u : ℝ) (y : ℍ) := Real.log (Z (s+u) y / Z s y)

theorem normalizer (s : ℝ) {u : ℝ} (hu : |u| ≤ 1 / 16) {q : ℍ} (hq : ‖q‖ ≤ 3/2) (n : ℕ) :
    ContDiffAt ℝ n (correction s u) q ∧
    taylorSize n (radius s) (correction s u) q ≤ 16*|u| := by
  let R := radius s
  have hp := radius_pos s
  have ha (v : SU2) (y : ℍ) (hy : y ∈ Metric.ball q R) :
      taylorSize n R (offset s q v) y ≤ 1 / 16 := by
    have hh : ‖y-q‖ ≤ R := (dist_eq_norm y q).symm.trans_le (Metric.mem_ball.mp hy).le
    refine (offset_size s q v n hp.le y).trans ?_
    calc
      _ ≤ (1 + |s|) * (R+R) := mul_le_mul (by linarith) (by linarith)
          (by positivity) (by positivity)
      _ = 1 / 16 := by unfold R radius; field_simp; ring
  have hb (v : SU2) (y : ℍ) (hy : y ∈ Metric.ball q R) :
      taylorSize n R (direct u v) y ≤ 2*|u| := by
    have hh : ‖y-q‖ ≤ R := (dist_eq_norm y q).symm.trans_le (Metric.mem_ball.mp hy).le
    exact (direct_size u v n hp.le y).trans ((mul_le_mul_of_nonneg_left
      (show ‖y‖ + R ≤ 2 by
        have hv : 2*R ≤ 1/2 := radius_small s
        linarith [norm_sub_norm_le y q]) (abs_nonneg u)).trans_eq (mul_comm _ _))
  have hz : correction s u = fun y =>
      Real.log (tiltMass (law s q) (offset s q + direct u) y /
        tiltMass (law s q) (offset s q) y) := by
    funext y; rw [centered_ratio]; rfl
  rw [hz,show 16*|u| = 8*(2*|u|) by ring]
  exact taylorSize_log_tilt Metric.isOpen_ball (Metric.mem_ball_self hp) hp
    (fun y _ => Continuous.stronglyMeasurable (by unfold offset direct pairing; fun_prop))
    (fun y _ => Continuous.stronglyMeasurable (by unfold direct pairing; fun_prop))
    (fun v _ _ => (offset_smooth _ _ v _).contDiffAt)
    (fun v _ _ => (direct_smooth _ v _).contDiffAt) ha hb (by linarith)

def change (s u : ℝ) (v : SU2) (y : ℍ) := Real.log (rho (s+u) y v / rho s y v)

theorem change_eq (s u : ℝ) (v : SU2) :
    change s u v = fun y => direct u v y + -correction s u y := by
  funext y
  rw [change,correction,Real.log_div (rho_pos ..).ne' (rho_pos ..).ne',rho,rho,
    Real.log_div (weight_pos ..).ne' (Z_pos ..).ne',Real.log_div (weight_pos ..).ne' (Z_pos ..).ne',
    Real.log_div (Z_pos ..).ne' (Z_pos ..).ne']
  simp only [weight,ContinuousMap.coe_mk,Real.log_exp,direct]
  ring

theorem jets (s : ℝ) {u : ℝ} (hu : |u| ≤ 1 / 16) (v : SU2)
    {q : ℍ} (hq : ‖q‖ ≤ 3/2) (n : ℕ) :
    ContDiffAt ℝ n (change s u v) q ∧ taylorSize n (radius s) (change s u v) q ≤ 18*|u| := by
  have hc := normalizer s hu hq n
  have hd := (direct_smooth u v n).contDiffAt (x := q)
  rw [change_eq]
  refine ⟨hd.add hc.1.neg,(taylorSize_add_le (radius_pos s) hd hc.1.neg).trans ?_⟩
  rw [taylorSize_neg]
  refine (add_le_add (direct_size u v n (radius_pos s).le q) hc.2).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right
    (show ‖q‖ + radius s ≤ 2 by linarith [radius_small s]) (abs_nonneg u)]


/-- The convergence radius is valid even when the path average is
on the boundary of the unit ball or at its center. -/
theorem analytic (s : ℝ) {u : ℝ} (hu : |u| ≤ 1 / 16) (v : SU2)
    {q : ℍ} (hq : ‖q‖ ≤ 1) :
    HasFPowerSeriesOnBall (change s u v) (taylorSeries (change s u v) q) q
      (ENNReal.ofReal (radius s)) := by
  have hh (y : ℍ) (hy : y ∈ Metric.ball q (radius s)) : ‖y‖ ≤ 3/2 := by
    have he := (dist_eq_norm y q).symm.trans_le (Metric.mem_ball.mp hy).le
    linarith [radius_small s,norm_sub_norm_le y q]
  exact hasFPowerSeriesOnBall_of_taylorSize (radius_pos s)
    (fun y hy n => (jets s hu v (hh y hy) n).1)
    (fun y hy n => (jets s hu v (hh y hy) n).2)

theorem normalizer_le (s u : ℝ) {q : ℍ} (hq : ‖q‖ ≤ 1) :
    Real.log (Z (s+u) q) - Real.log (Z s q) ≤ |u| := by
  have hp := CompactTransferGap.IntegralKernel.integrable_continuous_fun
    (volume : Measure SU2) (weight (s+u) q).continuous
  have hb := CompactTransferGap.IntegralKernel.integrable_continuous_fun
    (volume : Measure SU2) (weight s q).continuous
  have hh : Z (s+u) q ≤ Real.exp |u| * Z s q := by
    rw [Z,Z,← integral_const_mul]
    apply integral_mono hp (hb.const_mul _)
    intro w
    simp only [weight,ContinuousMap.coe_mk,← Real.exp_add,Real.exp_le_exp]
    have hw : u * pairing w q ≤ |u| :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_of_le_one_right (abs_nonneg _) ((abs_pairing_le ..).trans hq)))
    linarith
  have he := Real.log_le_log (Z_pos ..) hh
  rw [Real.log_mul (Real.exp_pos _).ne' (Z_pos ..).ne',Real.log_exp] at he
  exact sub_le_iff_le_add.mpr he

theorem raw_bound (s u : ℝ) (v : SU2) {q : ℍ} (hq : ‖q‖ ≤ 1) :
    |change s u v q| ≤ 2*|u| := by
  have hh : |correction s u q| ≤ |u| := by
    rw [correction,Real.log_div (Z_pos ..).ne' (Z_pos ..).ne']
    refine abs_le.mpr ⟨?_,normalizer_le s u hq⟩
    have he := normalizer_le (s+u) (-u) hq
    rw [add_neg_cancel_right, abs_neg] at he
    linarith
  rw [change_eq,two_mul]
  apply (abs_add_le ..).trans
  rw [abs_neg,direct,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) ((abs_pairing_le ..).trans hq)) hh

theorem ratio (s u : ℝ) (v : SU2) (q : ℍ) :
    rho (s+u) q v = rho s q v * Real.exp (change s u v q) := by
  rw [change,Real.exp_log (div_pos (rho_pos ..) (rho_pos ..)),mul_div_cancel₀ _ (rho_pos ..).ne']

open SU2CenteredBlock CenteredWords

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (B : Block X Y)

def insertion (s u : ℝ) (V : Field X SU2) (U : Field Y SU2) (l : X × Fin 4) :=
  change s u (V l) (B.center U l)

theorem insertion_bound (s u : ℝ) (V : Field X SU2) (U : Field Y SU2) (l : X × Fin 4) :
    |insertion B s u V U l| ≤ 2*|u| :=
  raw_bound s u (V l) (norm_mean_le ..)

theorem insertion_gauge (s u : ℝ) (V : Field X SU2) (U : Field Y SU2) (l : X × Fin 4)
    (g : Y → SU2) :
    insertion B s u (gauge B.coarse (g ∘ B.anchor) V) (gauge B.fine g U) l =
      insertion B s u V U l := by
  simp only [insertion,change,B.center_gauge,CenteredWords.gauge,Function.comp_apply,rho_frame]

variable [Fintype X]

theorem density (s u : ℝ) (V : Field X SU2) (U : Field Y SU2) :
    B.density (s+u) (V,U) =
      B.density s (V,U) * Real.exp (∑ l, insertion B s u V U l) := by
  change (∏ l, rho (s+u) (B.center U l) (V l)) =
    (∏ l, rho s (B.center U l) (V l)) * _
  rw [Real.exp_sum,← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => ratio ..


section Marginal

open scoped Classical
variable {ι : Type} [Fintype ι]

/-- A product of normalized link kernels with different precisions. -/
def product (q : ι → ℍ) (a : ι → ℝ) (V : ι → SU2) :=
  ∏ i, rho (a i) (q i) (V i)

def Reads (F : (ι → SU2) → ℝ) (A : Finset ι) : Prop :=
  ∀ V W, (∀ i ∈ A, V i = W i) → F V = F W

private def single (i : ι) (g : SU2) : ι → SU2 := fun j => if j = i then g else 1

private theorem average (i : ι) (q : ℍ) (a : ℝ) (G : (ι → SU2) → ℝ)
    (hg : Continuous G) (hi : ∀ g V, G (single i g * V) = G V) :
    (∫ V, G V * rho a q (V i)) = ∫ V, G V := by
  let f (V : ι → SU2) := G V * rho a q (V i)
  have hc : Continuous f := by unfold f rho; fun_prop
  have hh : Continuous (single i) := by
    apply continuous_pi
    intro j
    by_cases h : j = i <;> simp [single,h] <;> fun_prop
  have h : Continuous (fun p : (ι → SU2) × SU2 => f (single i p.2 * p.1)) := by fun_prop
  have he (V : ι → SU2) : (∫ g, f (single i g * V)) = G V := by
    simp only [f,hi,Pi.mul_apply,show ∀ g, single i g i = g by simp [single]]
    rw [integral_const_mul,integral_mul_right_eq_self (rho a q),integral_rho,mul_one]
  calc
    _ = ∫ g : SU2, ∫ V, f (single i g * V) := by
      simp_rw [integral_mul_left_eq_self f]
      simp [f]
    _ = ∫ V, G V := by
      rw [integral_integral_swap]
      · simp_rw [he]
      · exact (h.comp continuous_swap).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)

/-- Precision changes off the reads of a continuous observable
cancel exactly, at every fixed configuration of the preceding scale. -/
theorem restrict_product (q : ι → ℍ) (a b : ι → ℝ) (A : Finset ι)
    (F : (ι → SU2) → ℝ) (hc : Continuous F) (hf : Reads F A)
    (hab : ∀ i ∈ A, a i = b i) :
    (∫ V, F V * product q a V) = ∫ V, F V * product q b V := by
  suffices hh : ∀ (T : Finset ι) (c : ι → ℝ), (∀ i, i ∉ T → a i = c i) →
      Disjoint A T → (∫ V, F V * product q a V) = ∫ V, F V * product q c V by
    exact hh (univ \ A) b (fun i hi => hab i (by simpa using hi))
      (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro c he _
    rw [show a = c by ext i; exact he i (notMem_empty _)]
  | @insert i T hi ih =>
    intro c he hd
    have ha : i ∉ A := fun h => disjoint_left.mp hd h (mem_insert_self ..)
    let e := Function.update c i (a i)
    have he' : ∀ j, j ∉ T → a j = e j := by
      intro j hj
      by_cases h : j = i
      · simp [e,h]
      · rw [he j (by simp [h,hj])]; simp [e,h]
    have h' := ih e he' (Disjoint.mono_right (subset_insert i T) hd)
    rw [h']
    let G (V : ι → SU2) := F V * ∏ j ∈ univ.erase i, rho (c j) (q j) (V j)
    have hG : Continuous G := by unfold G rho; fun_prop
    have hV (g V) : G (single i g * V) = G V := by
      have hh : F (single i g * V) = F V := hf _ _ fun j hj => by
        have hji : j ≠ i := fun h => ha (h ▸ hj)
        simp [single,hji]
      unfold G
      rw [hh]
      refine congrArg (fun r : ℝ => F V * r) ?_
      refine prod_congr rfl fun j hj => ?_
      simp [single,ne_of_mem_erase hj]
    have hv (d : ι → ℝ) (h : ∀ j, j ≠ i → d j = c j) :
        (∫ V, F V * product q d V) = ∫ V, G V := by
      refine Eq.trans ?_ (average i (q i) (d i) G hG hV)
      apply integral_congr_ae
      filter_upwards with V
      rw [product,← prod_erase_mul _ _ (mem_univ i),← mul_assoc]
      refine congrArg (fun r : ℝ => F V * r * rho (d i) (q i) (V i)) ?_
      exact prod_congr rfl fun j hj => by rw [h j (ne_of_mem_erase hj)]
    exact (hv e (fun j hj => Function.update_of_ne hj _ _)).trans (hv c (by simp)).symm

end Marginal


open scoped Classical

/-- All other output links can be left at the old width, even
when the input is shared between the paths of different links. -/
theorem localized (s u : ℝ) (U : Field Y SU2) (A : Finset (X × Fin 4))
    (F : C(Field X SU2,ℝ)) (hf : Reads F A) :
    (∫ V, F V * B.density (s+u) (V,U)) =
      ∫ V, F V * B.density s (V,U) * Real.exp (∑ l ∈ A, insertion B s u V U l) := by
  let c (l : X × Fin 4) := if l ∈ A then s+u else s
  refine (restrict_product (B.center U) (fun _ => s+u) c A F F.continuous hf
    (by intro i hi; simp [c,hi])).trans ?_
  apply integral_congr_ae
  filter_upwards with V
  rw [mul_assoc,Real.exp_sum,← Finset.prod_ite_mem_eq A (fun l => Real.exp (insertion B s u V U l))]
  congr 1
  change product (B.center U) c V = (∏ l, rho s (B.center U l) (V l)) * _
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro l _
  by_cases h : l ∈ A
  · simp only [c,h,ite_true]
    exact ratio ..
  · simp [c,h]

end Mettapedia.QuantumTheory.YangMills.WilsonKernelPrecisionChange
