import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedNormalizerExtraction
import Mettapedia.QuantumTheory.YangMills.WilsonKineticCompletion
import Mettapedia.QuantumTheory.YangMills.WilsonCumulantVariance
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
/-!
# Exact finite-parameter extraction for the averaged SU(2) kernel

The retained coefficient is `s * (1 - radialMean s 1)`, rather than its
large-parameter limit `3/2`. It belongs to the existing completed kinetic
sector, with the sixteen ordered common-endpoint paths unchanged. The
normalized kernel has an exact Gaussian-constraint factorization with this
retained interaction and a smooth remainder.

The radial remainder has value and first derivative zero at the unit center.
For nonnegative `s`, on `[1/2,1]` its magnitude is at most `(s/2 + 424) * (1-r)^2`.
Along actual C² fine-link curves it has zero first and second derivatives
whenever the path mean has norm one; the radial acceleration contact is
included. Fine plaquette bounds give a volume-independent thermal value
bound. The complete one-step second variation is at most
`4210688 * (s+424) * epsilon` times the fine tangent mass; in the stated
thermal coupling window its beta-normalized coefficient is at most
`1819017216 * p^2 / beta`. These are genuine link-curve derivatives.
For `s>848` there are nonzero remainders on arbitrarily small regular actual
fields, so this is a nontrivial extraction.

The negative quartic constraint correction is retained in every exact
identity. Its sign alone is not an instability statement. These estimates
concern one actual kernel contribution, not the complete generated prior,
Haar-chart factors, regional normalizers or source-weighted bad sectors.
-/

noncomputable section
open Finset Set Filter MeasureTheory
open scoped Quaternion Topology ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Mettapedia.QuantumTheory.YangMills.WilsonFiniteKernelExtraction
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonBlockIntegration
open SU2WilsonAveragedClassical SU2WilsonAveragedKernel SU2WilsonAveragedHessian SU2WilsonAveragedNormalizer
open SU2WilsonAveragedNormalizerHessian SU2WilsonAveragedNormalizerExtraction
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedPaths SU2WilsonAveragedBlock

/-- The exact finite-parameter quadratic coefficient of the path normalizer. -/
def coefficient (s : ℝ) : ℝ:=s*(1-radialMean s 1)
/-- A gauge-invariant completion of that actual quadratic jet. -/
def retained (s : ℝ) (q : ℍ) : ℝ:=(coefficient s/2)*(1-‖q‖^2)
/-- The full residual radial cost, including the Gaussian-constraint correction. -/
def radial (s r : ℝ) : ℝ:=radialRemainder s r-(coefficient s/2)*(1-r^2)-(s/2)*(1-r)^2

lemma coefficient_nonneg {s : ℝ} (hs : 0≤s) : 0≤coefficient s:=
  mul_nonneg hs (sub_nonneg.mpr (radialMean_le_one s 1))
lemma coefficient_le {s : ℝ} (hs : 0≤s) : coefficient s≤8:=normalizer_coefficient_le hs
/-- Uniform finite-parameter error relative to the leading asymptotic coefficient. -/
lemma coefficient_error {s : ℝ} (hs : 0<s) : |coefficient s-(3/2:ℝ)|≤64/s:=
  pathVariance_coefficient_error hs

lemma radial_one (s : ℝ) : radial s 1=0 :=by simp [radial,radialRemainder]

lemma hasDerivAt_radial (s r : ℝ) :
    HasDerivAt (radial s) (s*(radialMean s r-1)+coefficient s*r+s*(1-r)) r := by
  have hh:=(hasDerivAt_radialRemainder s r).sub
    (((hasDerivAt_const r (1:ℝ)).sub ((hasDerivAt_id r).pow 2)).const_mul (coefficient s/2))
  have hh':=hh.sub (((hasDerivAt_const r (1:ℝ)).sub (hasDerivAt_id r)).pow 2 |>.const_mul (s/2))
  convert! hh' using 1; simp; ring

lemma deriv_radial_one (s : ℝ) : deriv (radial s) 1=0 :=by
  rw [(hasDerivAt_radial s 1).deriv]
  unfold coefficient
  ring

lemma hasDerivAt_deriv_radial (s r : ℝ) :
    HasDerivAt (deriv (radial s)) (s^2*radialVariance (s*r)+coefficient s-s) r := by
  have he : deriv (radial s)=(fun r=>s*(radialMean s r-1)+coefficient s*r+s*(1-r)) :=
    funext (fun r=>(hasDerivAt_radial s r).deriv)
  rw [he]
  have hh:=(((hasDerivAt_radialMean_variance s r).sub_const 1).const_mul s).add
    ((hasDerivAt_id r).const_mul (coefficient s))
  have hh':=hh.add (((hasDerivAt_const r (1:ℝ)).sub (hasDerivAt_id r)).const_mul s)
  convert! hh' using 1; ring

lemma radial_second_le {s r : ℝ} (hs : 0≤s) (hr : (1/2:ℝ)≤r) :
    |deriv (deriv (radial s)) r|≤s+424 := by
  have hh:=radialRemainder_second_le_fourSixteen hs hr
  rw [(hasDerivAt_deriv_radial s r).deriv]
  rw [(hasDerivAt_deriv_radialRemainder s r).deriv] at hh
  have hc0:=coefficient_nonneg hs
  have hc8:=coefficient_le hs
  apply abs_le.mpr
  constructor <;> linarith only [hh.1,hh.2,hc0,hc8,hs]

/-- The radial normalizer after its exact quadratic completion is removed. -/
def entropy (s r : ℝ) : ℝ := radialRemainder s r-(coefficient s/2)*(1-r^2)

lemma entropy_one (s : ℝ) : entropy s 1=0 := by simp [entropy,radialRemainder]

lemma hasDerivAt_entropy (s r : ℝ) :
    HasDerivAt (entropy s) (s*(radialMean s r-1)+coefficient s*r) r := by
  have hh:=(hasDerivAt_radialRemainder s r).sub
    (((hasDerivAt_const r (1:ℝ)).sub ((hasDerivAt_id r).pow 2)).const_mul (coefficient s/2))
  convert! hh using 1; simp; ring

lemma deriv_entropy_one (s : ℝ) : deriv (entropy s) 1=0 := by
  rw [(hasDerivAt_entropy s 1).deriv]
  unfold coefficient
  ring

lemma hasDerivAt_deriv_entropy (s r : ℝ) :
    HasDerivAt (deriv (entropy s)) (s^2*radialVariance (s*r)+coefficient s) r := by
  have he : deriv (entropy s)=(fun r=>s*(radialMean s r-1)+coefficient s*r) :=
    funext (fun r=>(hasDerivAt_entropy s r).deriv)
  rw [he]
  have hh:=(((hasDerivAt_radialMean_variance s r).sub_const 1).const_mul s).add
    ((hasDerivAt_id r).const_mul (coefficient s))
  convert! hh using 1; ring

lemma entropy_second_bounds {s r : ℝ} (hs : 0≤s) (hr : (1/2:ℝ)≤r) :
    0≤deriv (deriv (entropy s)) r ∧ deriv (deriv (entropy s)) r≤424 := by
  have hh:=radialRemainder_second_le_fourSixteen hs hr
  rw [(hasDerivAt_deriv_entropy s r).deriv]
  rw [(hasDerivAt_deriv_radialRemainder s r).deriv] at hh
  have hc0:=coefficient_nonneg hs
  have hc8:=coefficient_le hs
  constructor <;> linarith only [hh.1,hh.2,hc0,hc8]

/-- Convexity and the matched derivative give a global radial minimum at one. -/
lemma entropy_nonneg {s : ℝ} (hs : 0≤s) (r : ℝ) : 0≤entropy s r := by
  have hconv : ConvexOn ℝ Set.univ (entropy s) :=
    convexOn_univ_of_deriv2_nonneg
      (fun r=>(hasDerivAt_entropy s r).differentiableAt)
      (fun r=>(hasDerivAt_deriv_entropy s r).differentiableAt) (fun r=>by
        change 0≤deriv (deriv (entropy s)) r
        rw [(hasDerivAt_deriv_entropy s r).deriv]
        exact add_nonneg (mul_nonneg (sq_nonneg s) (radialVariance_nonneg _))
          (coefficient_nonneg hs))
  rcases lt_trichotomy r 1 with hr|rfl|hr
  · have hh:=hconv.slope_le_deriv (Set.mem_univ r) (Set.mem_univ 1) hr
      (hasDerivAt_entropy s 1).differentiableAt
    rw [deriv_entropy_one, slope_def_field, entropy_one] at hh
    have hp:= (div_le_iff₀ (sub_pos.mpr hr)).mp hh
    linarith only [hp]
  · rw [entropy_one]
  · have hh:=hconv.deriv_le_slope (Set.mem_univ 1) (Set.mem_univ r) hr
      (hasDerivAt_entropy s 1).differentiableAt
    rw [deriv_entropy_one, slope_def_field, entropy_one] at hh
    have hp:= (le_div_iff₀ (sub_pos.mpr hr)).mp hh
    linarith only [hp]

lemma abs_deriv_entropy_le {s r : ℝ} (hs : 0≤s) (hr : (1/2:ℝ)≤r) (hr1 : r≤1) :
    |deriv (entropy s) r|≤424*(1-r) := by
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment'
    (f:=deriv (entropy s)) (f':=deriv (deriv (entropy s))) (a:=r) (b:=1) (C:=424)
    (fun x _=>by simpa only [(hasDerivAt_deriv_entropy s x).deriv] using
      (hasDerivAt_deriv_entropy s x).hasDerivWithinAt)
    (fun x hx=>by
      have hb:=entropy_second_bounds hs (hr.trans hx.1)
      simpa only [Real.norm_eq_abs, abs_le] using
        (show -(424:ℝ)≤deriv (deriv (entropy s)) x ∧
          deriv (deriv (entropy s)) x≤424 from ⟨by linarith only [hb.1],hb.2⟩))
    1 ⟨hr1,le_rfl⟩
  simpa only [deriv_entropy_one,zero_sub,norm_neg,Real.norm_eq_abs] using hh

lemma entropy_upper {s r : ℝ} (hs : 0≤s) (hr : (1/2:ℝ)≤r) (hr1 : r≤1) :
    entropy s r≤424*(1-r)^2 := by
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment'
    (f:=entropy s) (f':=deriv (entropy s)) (a:=r) (b:=1) (C:=424*(1-r))
    (fun x _=>by simpa only [(hasDerivAt_entropy s x).deriv] using
      (hasDerivAt_entropy s x).hasDerivWithinAt)
    (fun x hx=>by
      have hb:=abs_deriv_entropy_le hs (hr.trans hx.1) hx.2.le
      exact (show ‖deriv (entropy s) x‖≤424*(1-x) by simpa using hb).trans
        (by nlinarith only [hx.1]))
    1 ⟨hr1,le_rfl⟩
  rw [entropy_one,zero_sub,norm_neg,Real.norm_eq_abs] at hh
  have hp:=le_abs_self (entropy s r)
  nlinarith only [hh,hp]

/-- The entropy and the negative constraint correction are bounded separately. -/
lemma radial_bounds {s r : ℝ} (hs : 0≤s) (hr : (1/2:ℝ)≤r) (hr1 : r≤1) :
    -(s/2)*(1-r)^2≤radial s r ∧ radial s r≤(424-s/2)*(1-r)^2 := by
  have h0:=entropy_nonneg hs r
  have hu:=entropy_upper hs hr hr1
  change -(s/2)*(1-r)^2≤entropy s r-(s/2)*(1-r)^2 ∧
    entropy s r-(s/2)*(1-r)^2≤(424-s/2)*(1-r)^2
  constructor <;> nlinarith only [h0,hu]

/-- A nonzero quartic correction is present at every nonunit regular radius. -/
lemma radial_neg {s r : ℝ} (hs : 848<s) (hr : (1/2:ℝ)≤r) (hr1 : r<1) :
    radial s r<0 := by
  have hh:=(radial_bounds (by linarith only [hs]) hr hr1.le).2
  have hp : 0<(1-r)^2:=sq_pos_of_pos (sub_pos.mpr hr1)
  have hn : 424-s/2<0:=by linarith only [hs]
  exact hh.trans_lt (mul_neg_of_neg_of_pos hn hp)


/-- Smooth quaternion expression for the complete finite-parameter residual. -/
def remainder (s : ℝ) (q : ℍ) : ℝ :=
  gaussianRemainder s q+((3/4:ℝ)-coefficient s/2)*(1-‖q‖^2)

@[fun_prop] lemma contDiff_remainder (s : ℝ) (k : ℕ) : ContDiff ℝ k (remainder s) := by
  unfold remainder
  exact (contDiff_gaussianRemainder s k).add
    (contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ)))

lemma remainder_eq (s : ℝ) (q : ℍ) : remainder s q=radial s ‖q‖ := by
  rw [remainder,gaussianRemainder_eq]
  unfold radial SU2WilsonAveragedNormalizerExtraction.remainder
  ring

/-- The actual relative kernel cost, with every fine-field term explicit. -/
lemma split (s : ℝ) (q : ℍ) (v : SU2) :
    relativeKernelCost s q v=(s/2)*‖quaternion v-q‖^2+retained s q+remainder s q := by
  rw [relativeKernelCost_gaussian_split]
  unfold retained remainder leading
  ring

/-- Exact factorization of the unchanged normalized Haar kernel. -/
lemma rho_split (s : ℝ) (q : ℍ) (v : SU2) :
    rho s q v=rho s 1 1*Real.exp (-((s/2)*‖quaternion v-q‖^2+retained s q+remainder s q)) := by
  rw [rho_gaussian_split]
  congr 3
  unfold retained remainder leading
  ring

/-- The completion is a finite sum of actual, ordered relative Wilson loops. -/
lemma retained_actual_loops (s : ℝ) {n : ℕ} (U : Field (doubleIndex n)) (l : Link 4 n) :
    retained s (mean U l)=(coefficient s/512)*∑b : PathIndex,∑c : PathIndex,
      potential (path U l b*(path U l c)⁻¹) := by
  have hh:=leading_mean_eq_loop_sum U l
  unfold leading at hh
  unfold retained
  calc
    _=(2*coefficient s/3)*((3/4:ℝ)*(1-‖mean U l‖^2)):=by ring
    _= _ :=by rw [hh];ring

/-- The finite coefficient belongs to the existing centering completion sector. -/
lemma retained_actual_completion (s : ℝ) {n : ℕ} (U : Field (doubleIndex n)) (l : Link 4 n) :
    WilsonKineticCompletion.completion
      (WilsonKineticCompletion.centeringCoefficient (ι:=PathIndex) (coefficient s/256))
      (path U l)=retained s (mean U l) := by
  rw [WilsonKineticCompletion.completion_centering,retained_actual_loops]
  ring

lemma abs_radial_le {s r : ℝ} (hs : 0≤s) (hr : (1/2:ℝ)≤r) (hr1 : r≤1) :
    |radial s r|≤(s/2+424)*(1-r)^2 := by
  have hh:=radial_bounds hs hr hr1
  apply abs_le.mpr
  constructor <;> nlinarith only [hh.1,hh.2,sq_nonneg (1-r),mul_nonneg hs (sq_nonneg (1-r))]

lemma remainder_regular {s : ℝ} (hs : 0≤s) (q : ℍ) (hq : (1/2:ℝ)≤‖q‖) (hq1 : ‖q‖≤1) :
    |remainder s q|≤(s/2+424)*(1-‖q‖)^2 := by
  rw [remainder_eq]
  exact abs_radial_le hs hq hq1

/-- Constants precede volume and all regular fine fields. -/
lemma remainder_fine_regular {s ε : ℝ} (hs : 0≤s) (hε : 0≤ε) (hε1 : ε≤1/4096)
    {n : ℕ} (U : Field (doubleIndex n))
    (hU : ∀p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i=>U (linkAt p i)))≤ε)
    (l : Link 4 n) : |remainder s (mean U l)|≤(s/2+424)*(2048*ε)^2 := by
  apply (remainder_regular hs _ (SU2WilsonAveragedCurvature.norm_mean_ge_half U hε hε1 hU l)
    (norm_mean_le U l)).trans
  have hd:=norm_defect_le_meanDefect U l
  have hm:=SU2WilsonAveragedCurvature.meanDefect_le U hε hU l
  apply mul_le_mul_of_nonneg_left _ (by linarith only [hs])
  have hn : 0≤1-‖mean U l‖:=sub_nonneg.mpr (norm_mean_le U l)
  exact pow_le_pow_left₀ hn (hd.trans hm) 2

/-- The complete radial chain rule retains the acceleration contact. -/
lemma radial_curve_second {r : ℝ → ℝ} {x : ℝ} (hr : ContDiffAt ℝ 2 r x) (s : ℝ) :
    HasDerivAt (deriv (fun t=>radial s (r t)))
      ((deriv (deriv (radial s)) (r x))*(deriv r x)^2+
        (deriv (radial s) (r x))*deriv (deriv r) x) x := by
  have hd : HasDerivAt r (deriv r x) x:=(hr.differentiableAt (by norm_num)).hasDerivAt
  have hdc : ContDiffAt ℝ 1 (deriv r) x:=hr.derivWithin (by norm_num)
  have hdd:=(hdc.differentiableAt (by norm_num)).hasDerivAt
  have hh:=((hasDerivAt_deriv_radial s (r x)).comp x hd).mul hdd
  rw [←(hasDerivAt_deriv_radial s (r x)).deriv] at hh
  simp only [Function.comp_apply] at hh
  have hh' : HasDerivAt (fun t=>deriv (radial s) (r t)*deriv r t)
      (deriv (deriv (radial s)) (r x)*(deriv r x)^2+
        deriv (radial s) (r x)*deriv (deriv r) x) x:=by
    convert! hh using 1; ring
  apply hh'.congr_of_eventuallyEq
  filter_upwards [hr.eventually (by norm_num)] with t ht
  rw [(hasDerivAt_radial s (r t)).deriv]
  exact ((hasDerivAt_radial s (r t)).comp t
    (ht.differentiableAt (by norm_num)).hasDerivAt).deriv

/-- Vanishing second jet along every actual C² link curve at unit-center fields. -/
lemma remainder_mean_two_jet {n : ℕ} (U : ℝ → Field (doubleIndex n))
    (hU : ∀e,ContDiff ℝ 2 (fun t=>quaternion (U t e))) (s : ℝ) (l : Link 4 n) {x : ℝ}
    (hx : ‖mean (U x) l‖=1) :
    remainder s (mean (U x) l)=0 ∧
    HasDerivAt (fun t=>remainder s (mean (U t) l)) 0 x ∧
    HasDerivAt (deriv (fun t=>remainder s (mean (U t) l))) 0 x := by
  have hn : mean (U x) l≠0:=by intro h;simp [h] at hx
  have hr : ContDiffAt ℝ 2 (fun t=>‖mean (U t) l‖) x:=
    (contDiff_mean_curve U hU l).contDiffAt.norm ℝ hn
  have hm : IsLocalMax (fun t=>‖mean (U t) l‖) x:=by
    filter_upwards [] with t
    rw [hx]
    exact norm_mean_le (U t) l
  have hd:=hm.deriv_eq_zero
  have hfirst:=((hasDerivAt_radial s ‖mean (U x) l‖).comp x (h := fun t => ‖mean (U t) l‖)
    (hr.differentiableAt (by norm_num)).hasDerivAt)
  have hsecond:=radial_curve_second hr s
  change HasDerivAt (fun t=>radial s ‖mean (U t) l‖) _ x at hfirst
  simp_rw [←remainder_eq] at hfirst hsecond
  simp only [hx,hd,zero_pow (by decide : 2≠0),deriv_radial_one,mul_zero,zero_mul,add_zero] at hsecond
  have he : s*(radialMean s 1-1)+coefficient s=0:=by unfold coefficient;ring
  simp only [hx,mul_one,sub_self,mul_zero,add_zero,he,zero_mul] at hfirst
  exact ⟨by rw [remainder_eq,hx,radial_one],hfirst,hsecond⟩


/-- A per-kernel thermal value estimate, uniform in volume in the indicated coupling window. -/
lemma remainder_thermal {β₀ β p : ℝ} (hβ₀ : 0≤β₀) (hβ : 1≤β)
    (hwindow : β₀≤2*β) (hsmall : p^2/β≤1/4096) {n : ℕ} (U : Field (doubleIndex n))
    (hU : ∀π : Plaquette 4 (doubleIndex n),potential (holonomy (fun i=>U (linkAt π i)))≤p^2/β)
    (l : Link 4 n) : |remainder (4*β₀) (mean U l)|≤(1795162112:ℝ)*p^4/β := by
  have hβpos : 0<β:=by linarith only [hβ]
  have hh:=remainder_fine_regular (s:=4*β₀) (ε:=p^2/β) (mul_nonneg (by norm_num) hβ₀)
    (div_nonneg (sq_nonneg p) hβpos.le) hsmall U hU l
  have hc : (4*β₀)/2+424≤428*β:=by linarith only [hwindow,hβ]
  calc
    _≤ ((4*β₀)/2+424)*(2048*(p^2/β))^2:=hh
    _≤ (428*β)*(2048*(p^2/β))^2:=mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _= _ :=by field_simp;ring


lemma remainder_gauge {n : ℕ} (s : ℝ) (g : Site 4 (doubleIndex n) → SU2)
    (U : Field (doubleIndex n)) (l : Link 4 n) :
    remainder s (mean (WilsonDyadicGeometry.gaugeAct g U) l)=remainder s (mean U l) := by
  rw [remainder_eq,remainder_eq,mean_gauge,norm_mul,norm_mul,norm_quaternion,
    norm_quaternion,one_mul,mul_one]

lemma retained_gauge {n : ℕ} (s : ℝ) (g : Site 4 (doubleIndex n) → SU2)
    (U : Field (doubleIndex n)) (l : Link 4 n) :
    retained s (mean (WilsonDyadicGeometry.gaugeAct g U) l)=retained s (mean U l) := by
  rw [retained,retained,mean_gauge,norm_mul,norm_mul,norm_quaternion,
    norm_quaternion,one_mul,mul_one]

private def spike (u : SU2) : Field (doubleIndex 0) := fun e=>
  if e=((0 : Site 4 (doubleIndex 0)),(3 : Fin 4)) then u else 1

private lemma spike_path (u : SU2) (ε : MaxwellAveragedBlock.Cell 4) :
    path (spike u) ((0 : Site 4 0),(3 : Fin 4)) ε=
      if ε 0=0 ∧ ε 1=0 ∧ ε 2=0 then u else 1 := by
  have he : ε=![ε 0,ε 1,ε 2,ε 3]:=by ext i;fin_cases i <;> rfl
  rw [he]
  generalize ε 0=a, ε 1=b, ε 2=c, ε 3=d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [path,connector,walk,directions,spike,MaxwellAveragedBlock.cellPoint,doubleSite,doubleCoordinate,step,MaxwellAveragedBlock.cellOffset,
      doubleIndex,funext_iff,Fin.forall_fin_succ] <;> simp +decide


lemma coefficient_thermal {s : ℝ} (hs : 128≤s) : 1≤coefficient s ∧ coefficient s≤2 := by
  have hp : 0<s:=by linarith only [hs]
  have hh:=abs_le.mp (coefficient_error hp)
  have he : 64/s≤(1/2:ℝ):=(div_le_iff₀ hp).mpr (by linarith only [hs])
  constructor <;> linarith only [hh.1,hh.2,he]

private lemma spike_mean (u : SU2) :
    mean (spike u) ((0 : Site 4 0),(3 : Fin 4))=(7/8:ℝ) • (1:ℍ)+(1/8:ℝ) • quaternion u := by
  let f : PathIndex → Prop:=fun ε=>ε 0=0 ∧ ε 1=0 ∧ ε 2=0
  have he (ε : PathIndex) : quaternion (path (spike u) ((0 : Site 4 0),(3 : Fin 4)) ε)=
      if f ε then quaternion u else 1 :=by rw [spike_path];split_ifs <;> simp_all
  have h2 : (univ.filter f).card=2:=by decide
  have h14 : (univ.filter (fun ε=>¬f ε)).card=14:=by decide
  rw [mean]
  simp_rw [he]
  rw [sum_ite]
  simp only [sum_const,h2,h14]
  simp only [←Nat.cast_smul_eq_nsmul ℝ,smul_add,smul_smul]
  norm_num
  module

private lemma spike_potential (u : SU2) (p : Plaquette 4 (doubleIndex 0)) :
    potential (holonomy (fun i=>spike u (linkAt p i)))≤potential u := by
  let e : Link 4 (doubleIndex 0):=(0,3)
  by_cases hex : ∃i : Fin 4,linkAt p i=e
  · obtain ⟨i,hi⟩:=hex
    have hn (j : Fin 4) (hj : j≠i) : linkAt p j≠e:=by
      intro h
      exact hj (linkAt_injective p (h.trans hi.symm))
    have hinv : potential u⁻¹=potential u:=by
      simp only [Thermal.potential_eq,scalar_eq_quaternion_re,quaternion_inv,Quaternion.inv_def,normSq_quaternion,inv_one,one_smul,Quaternion.re_star]
    fin_cases i
    · change linkAt p (0 : Fin 4)=e at hi
      simp [spike,holonomy,show ((0 : Site 4 (doubleIndex 0)),(3 : Fin 4))=e from rfl,hi,hn]
    · change linkAt p (1 : Fin 4)=e at hi
      simp [spike,holonomy,show ((0 : Site 4 (doubleIndex 0)),(3 : Fin 4))=e from rfl,hi,hn]
    · change linkAt p (2 : Fin 4)=e at hi
      simp [spike,holonomy,show ((0 : Site 4 (doubleIndex 0)),(3 : Fin 4))=e from rfl,hi,hn,hinv]
    · change linkAt p (3 : Fin 4)=e at hi
      simp [spike,holonomy,show ((0 : Site 4 (doubleIndex 0)),(3 : Fin 4))=e from rfl,hi,hn,hinv]
  · have hn (i : Fin 4) : linkAt p i≠e:=by intro h;exact hex ⟨i,h⟩
    simp only [spike,show ((0 : Site 4 (doubleIndex 0)),(3 : Fin 4))=e from rfl,
      hn,ite_false,holonomy,one_mul,inv_one]
    simpa only [Thermal.potential_eq,scalar_eq_quaternion_re,quaternion_one,Quaternion.re_one,sub_self] using (potential_bounds u).1

private lemma spike_mean_norm_sq (u : SU2) :
    ‖mean (spike u) ((0 : Site 4 0),(3 : Fin 4))‖^2=
      (25/32:ℝ)+(7/32:ℝ)*Thermal.scalar u := by
  rw [spike_mean,norm_add_sq_real,norm_smul,norm_smul,norm_one,norm_quaternion,
    real_inner_smul_left,real_inner_smul_right,Quaternion.inner_def]
  simp only [Quaternion.re_star,one_mul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<7/8),abs_of_pos (by norm_num : (0:ℝ)<1/8),
    scalar_eq_quaternion_re]
  ring

private lemma spike_mean_lower (u : SU2) :
    (3/4:ℝ)≤‖mean (spike u) ((0 : Site 4 0),(3 : Fin 4))‖ := by
  have hh:=spike_mean_norm_sq u
  have hs:=Thermal.scalar_bounds u
  have hp:=norm_nonneg (mean (spike u) ((0 : Site 4 0),(3 : Fin 4)))
  nlinarith only [hh,hs.1,hp]

/-- A genuine torus field has nonzero remainder inside every positive regular radius. -/
lemma nonzero_regular_remainder {s ε : ℝ} (hs : 848<s) (hε : 0<ε) (hε1 : ε≤1/4096) :
    ∃U : Field (doubleIndex 0),
      (∀π : Plaquette 4 (doubleIndex 0),potential (holonomy (fun i=>U (linkAt π i)))≤ε) ∧
      (1/2:ℝ)≤‖mean U ((0 : Site 4 0),(3 : Fin 4))‖ ∧
      remainder s (mean U ((0 : Site 4 0),(3 : Fin 4)))<0 := by
  let t:=Real.sqrt (2*ε)
  have ht0 : 0<t:=Real.sqrt_pos.mpr (by linarith only [hε])
  have ht1 : t<1:=by
    apply (Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).mpr
    linarith only [hε1]
  have htpi : t<Real.pi:=ht1.trans (lt_of_lt_of_le (by norm_num : (1:ℝ)<2) Real.two_le_pi)
  have hc : Real.cos t<1:=by
    simpa only [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi
      (show (0:ℝ)≤0 by norm_num) htpi.le ht0
  let u:=su2CartanElement t
  have hscalar : Thermal.scalar u<1:=by
    have hh:=potential_cartan t
    rw [Thermal.potential_eq] at hh
    dsimp [u]
    linarith only [hc,hh]
  refine ⟨spike u,?_,?_,?_⟩
  · intro π
    apply (spike_potential u π).trans
    have hh:=potential_cartan_le t
    have htsq : t^2=2*ε:=Real.sq_sqrt (by linarith only [hε])
    change potential (su2CartanElement t)≤ε
    linarith only [hh,htsq]
  · linarith only [spike_mean_lower u]
  · rw [remainder_eq]
    apply radial_neg hs (by linarith only [spike_mean_lower u])
    have hh:=spike_mean_norm_sq u
    have hp:=norm_nonneg (mean (spike u) ((0 : Site 4 0),(3 : Fin 4)))
    nlinarith only [hh,hscalar,hp]


lemma unit_tangent_inner_zero {f : ℝ → ℍ} {x a : ℝ} (hf : UnitCurveJet f x a) :
    ⟪f x,deriv f x⟫_ℝ=0 := by
  have hd:=(hf.smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt (x:=x)
  have hh:=hd.inner ℝ hd
  have hz : HasDerivAt (fun t=>⟪f t,f t⟫_ℝ) 0 x:=by
    simp_rw [real_inner_self_eq_norm_sq,hf.unit,one_pow]
    exact hasDerivAt_const x 1
  have he:=hh.unique hz
  have hsym : ⟪deriv f x,f x⟫_ℝ=⟪f x,deriv f x⟫_ℝ:=real_inner_comm _ _
  linarith only [he,hsym]

/-- Unit tangent cancellation is charged by path dispersion, not by a counting-metric gap. -/
lemma mean_inner_speed_le (P : PathIndex → ℝ → ℍ) (a : PathIndex → ℝ) (x : ℝ)
    (hP : ∀ε,UnitCurveJet (P ε) x (a ε)) :
    ⟪meanCurve P x,deriv (meanCurve P) x⟫_ℝ^2≤
      (1-‖meanCurve P x‖^2)*((1/16:ℝ)*∑ε,a ε^2) := by
  let m:=meanCurve P x
  let f : PathIndex → ℝ:=fun ε=>‖m-P ε x‖
  have hm : m=SU2WilsonAveragedCurvature.average (fun ε=>P ε x):=rfl
  have hvar:=SU2WilsonAveragedCurvature.average_centered_norm_sq (fun ε=>P ε x)
    (fun ε=>(hP ε).unit x)
  rw [←hm] at hvar
  have hvars : (1/16:ℝ)*∑ε,(f ε)^2=1-‖m‖^2:=by
    simpa only [f,norm_sub_rev] using hvar
  have he : ⟪m,deriv (meanCurve P) x⟫_ℝ=
      (1/16:ℝ)*∑ε,⟪m-P ε x,deriv (P ε) x⟫_ℝ := by
    rw [deriv_meanCurve _ (fun ε=>(hP ε).smooth.differentiable (by norm_num)),
      real_inner_smul_right,inner_sum]
    simp_rw [inner_sub_left,unit_tangent_inner_zero (hP _),sub_zero]
  have hsum : 0≤∑ε,f ε*a ε:=sum_nonneg (fun ε _=>mul_nonneg (norm_nonneg _) (hP ε).nonneg)
  have habs : |⟪m,deriv (meanCurve P) x⟫_ℝ|≤(1/16:ℝ)*∑ε,f ε*a ε:=by
    rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/16)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro ε _
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hP ε).speed (norm_nonneg _))
  have hsq:=pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs,mul_pow] at hsq
  have hcs : (∑ε,f ε*a ε)^2≤(∑ε,(f ε)^2)*(∑ε,(a ε)^2):=
    sum_mul_sq_le_sq_mul_sq univ f a
  calc
    _≤(1/16:ℝ)^2*(∑ε,f ε*a ε)^2:=hsq
    _≤(1/16:ℝ)^2*((∑ε,(f ε)^2)*(∑ε,(a ε)^2)):=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _= _ :=by change _=(1-‖m‖^2)*((1/16:ℝ)*∑ε,a ε^2);rw [←hvars];ring

/-- The radial speed vanishes quantitatively as the unitary paths align. -/
lemma mean_radius_speed_le (P : PathIndex → ℝ → ℍ) (a : PathIndex → ℝ) (x : ℝ)
    (hP : ∀ε,UnitCurveJet (P ε) x (a ε)) (hr : (1/2:ℝ)≤‖meanCurve P x‖) :
    (deriv (fun t=>‖meanCurve P t‖) x)^2≤
      8*(1-‖meanCurve P x‖)*((1/16:ℝ)*∑ε,a ε^2) := by
  let r:=‖meanCurve P x‖
  let v:=deriv (fun t=>‖meanCurve P t‖) x
  let A:=(1/16:ℝ)*∑ε,a ε^2
  have hA : 0≤A:=mul_nonneg (by norm_num) (sum_nonneg (fun ε _=>sq_nonneg _))
  have hrpos : 0<r:=by dsimp [r];linarith only [hr]
  have hm:=contDiff_meanCurve P (fun ε=>(hP ε).smooth)
  have hn:=SU2WilsonAveragedHessian.hasDerivAt_norm
    (hm.differentiable (by norm_num)).differentiableAt.hasDerivAt
    (norm_pos_iff.mp hrpos)
  have he : v*r=⟪meanCurve P x,deriv (meanCurve P) x⟫_ℝ:=
    (eq_div_iff (ne_of_gt hrpos)).mp hn.deriv
  have hesq:=congrArg (fun z : ℝ=>z^2) he
  rw [mul_pow] at hesq
  have hi:=mean_inner_speed_le P a x hP
  change _≤(1-r^2)*A at hi
  rw [←hesq] at hi
  have hr4 : (1/4:ℝ)≤r^2:=by change (1/2:ℝ)≤r at hr;nlinarith only [hr]
  have h1:=mul_le_mul_of_nonneg_left hr4 (sq_nonneg v)
  have hd : 1-r^2≤2*(1-r):=by nlinarith only [sq_nonneg (1-r)]
  have h2:=mul_le_mul_of_nonneg_right hd hA
  change v^2≤8*(1-r)*A
  nlinarith only [hi,h1,h2]


/-- The full radial acceleration, including all path acceleration contacts. -/
lemma mean_radius_acceleration_le (P : PathIndex → ℝ → ℍ) (a : PathIndex → ℝ) (x : ℝ)
    (hP : ∀ε,UnitCurveJet (P ε) x (a ε)) (hr : (1/2:ℝ)≤‖meanCurve P x‖) :
    |deriv (deriv (fun t=>‖meanCurve P t‖)) x|≤
      3*((1/16:ℝ)*∑ε,a ε^2) := by
  let r:=‖meanCurve P x‖
  let v:=deriv (fun t=>‖meanCurve P t‖) x
  let m:=‖deriv (meanCurve P) x‖^2
  let z:=⟪meanCurve P x,deriv (deriv (meanCurve P)) x⟫_ℝ
  let A:=(1/16:ℝ)*∑ε,a ε^2
  have hA : 0≤A:=mul_nonneg (by norm_num) (sum_nonneg (fun ε _=>sq_nonneg _))
  have hrpos : 0<r:=by dsimp [r];linarith only [hr]
  have hne : meanCurve P x≠0:=norm_pos_iff.mp hrpos
  have hm:=contDiff_meanCurve P (fun ε=>(hP ε).smooth)
  have hv : v^2≤m:=deriv_norm_sq_le (hm.differentiable (by norm_num)) hne
  have hj:=meanCurve_jet_bounds P a x hP
  have hz : |z|≤r*‖deriv (deriv (meanCurve P)) x‖:=abs_real_inner_le_norm _ _
  rw [(hasDerivAt_deriv_norm_general hm hne).deriv,abs_div,abs_of_pos hrpos]
  apply (div_le_iff₀ hrpos).mpr
  change |m-v^2+z|≤3*A*r
  have hmA : m≤A:=hj.1
  have haa : ‖deriv (deriv (meanCurve P)) x‖≤A:=hj.2
  calc
    _≤|m-v^2|+|z|:=abs_add_le _ _
    _≤m+r*‖deriv (deriv (meanCurve P)) x‖:=by
      rw [abs_of_nonneg (sub_nonneg.mpr hv)]
      exact add_le_add (sub_le_self _ (sq_nonneg v)) hz
    _≤A+r*A:=add_le_add hmA (mul_le_mul_of_nonneg_left haa hrpos.le)
    _≤_:=by
      have hh:=mul_le_mul_of_nonneg_right hr hA
      change (1/2:ℝ)*A≤r*A at hh
      linarith only [hh]


/-- The exact finite jet removes the constant term in the radial first response. -/
lemma abs_deriv_radial_le {s r : ℝ} (hs : 0≤s) (hr : (1/2:ℝ)≤r) (hr1 : r≤1) :
    |deriv (radial s) r|≤(s+424)*(1-r) := by
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment'
    (f:=deriv (radial s)) (f':=deriv (deriv (radial s))) (a:=r) (b:=1) (C:=s+424)
    (fun x _=>by simpa only [(hasDerivAt_deriv_radial s x).deriv] using
      (hasDerivAt_deriv_radial s x).hasDerivWithinAt)
    (fun x hx=>by simpa only [Real.norm_eq_abs] using radial_second_le hs (hr.trans hx.1))
    1 ⟨hr1,le_rfl⟩
  simpa only [deriv_radial_one,zero_sub,norm_neg,Real.norm_eq_abs] using hh

/-- The second response gains the actual path dispersion, including the acceleration contact. -/
lemma remainder_meanCurve_second_le (P : PathIndex → ℝ → ℍ) (a : PathIndex → ℝ) (x : ℝ)
    (hP : ∀ε,UnitCurveJet (P ε) x (a ε)) {s : ℝ} (hs : 0≤s)
    (hr : (1/2:ℝ)≤‖meanCurve P x‖) :
    |deriv (deriv (fun t=>remainder s (meanCurve P t))) x|≤
      (s+424)*(1-‖meanCurve P x‖)*(∑ε,a ε^2) := by
  let r:=‖meanCurve P x‖
  let v:=deriv (fun t=>‖meanCurve P t‖) x
  let w:=deriv (deriv (fun t=>‖meanCurve P t‖)) x
  let A:=(1/16:ℝ)*∑ε,a ε^2
  have hA : 0≤A:=mul_nonneg (by norm_num) (sum_nonneg (fun ε _=>sq_nonneg _))
  have hr1 : r≤1:=SU2WilsonAveragedCurvature.norm_average_le_one (fun ε=>P ε x)
    (fun ε=>(hP ε).unit x |>.le)
  have hrpos : 0<r:=by dsimp [r];linarith only [hr]
  have hne : meanCurve P x≠0:=norm_pos_iff.mp hrpos
  have hm:=contDiff_meanCurve P (fun ε=>(hP ε).smooth)
  have hd:=radial_curve_second (hm.contDiffAt.norm ℝ hne) s
  simp_rw [←remainder_eq] at hd
  rw [hd.deriv]
  change |deriv (deriv (radial s)) r*v^2+deriv (radial s) r*w|≤_
  have hsecond:=radial_second_le hs hr
  have hfirst:=abs_deriv_radial_le hs hr hr1
  have hv:=mean_radius_speed_le P a x hP hr
  have hw:=mean_radius_acceleration_le P a x hP hr
  change v^2≤8*(1-r)*A at hv
  change |w|≤3*A at hw
  have hC : 0≤s+424:=by linarith only [hs]
  have hδ : 0≤1-r:=sub_nonneg.mpr hr1
  calc
    _≤|deriv (deriv (radial s)) r*v^2|+|deriv (radial s) r*w|:=abs_add_le _ _
    _≤(s+424)*v^2+((s+424)*(1-r))*|w|:=by
      rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg v)]
      exact add_le_add (mul_le_mul_of_nonneg_right hsecond (sq_nonneg v))
        (mul_le_mul_of_nonneg_right hfirst (abs_nonneg w))
    _≤(s+424)*(8*(1-r)*A)+((s+424)*(1-r))*(3*A):=
      add_le_add (mul_le_mul_of_nonneg_left hv hC)
        (mul_le_mul_of_nonneg_left hw (mul_nonneg hC hδ))
    _=11*((s+424)*(1-r)*A):=by ring
    _≤16*((s+424)*(1-r)*A):=by
      have hh:=mul_nonneg (mul_nonneg hC hδ) hA
      linarith only [hh]
    _= _ :=by dsimp [A];ring


/-- All actual ordered paths and their endpoint connectors enter this local response. -/
lemma remainder_path_second_le {n : ℕ} (U : ℝ → Field (doubleIndex n))
    (a : Link 4 (doubleIndex n) → ℝ) (x : ℝ)
    (hU : ∀e,UnitCurveJet (fun t=>quaternion (U t e)) x (a e)) {s : ℝ} (hs : 0≤s)
    (l : Link 4 n) (hhalf : (1/2:ℝ)≤‖mean (U x) l‖) :
    |deriv (deriv (fun t=>remainder s (mean (U t) l))) x|≤
      (s+424)*(1-‖mean (U x) l‖)*∑ε : PathIndex,(pathBudget a l ε)^2 := by
  let P : PathIndex → ℝ → ℍ:=fun ε t=>quaternion (path (U t) l ε)
  exact remainder_meanCurve_second_le P (fun ε=>pathBudget a l ε) x
    (fun ε=>unitCurveJet_path U a x hU l ε) hs hhalf

/-- Curvature makes the full one-step remainder second variation small, uniformly in volume. -/
lemma remainder_step_second_small {n : ℕ} (U : ℝ → Field (doubleIndex n))
    (a : Link 4 (doubleIndex n) → ℝ)
    (hU : ∀e,UnitCurveJet (fun t=>quaternion (U t e)) 0 (a e))
    {s ε : ℝ} (hs : 0≤s) (hε : 0≤ε) (hε1 : ε≤1/4096)
    (hcurv : ∀p : Plaquette 4 (doubleIndex n),
      potential (holonomy (fun i=>U 0 (linkAt p i)))≤ε) :
    |deriv (deriv (fun t=>∑l : Link 4 n,remainder s (mean (U t) l))) 0|≤
      4210688*(s+424)*ε*MaxwellAveragedGap.mass a := by
  let f (l : Link 4 n) (t : ℝ):=remainder s (mean (U t) l)
  have hM (l : Link 4 n) : ContDiff ℝ 2 (fun t=>mean (U t) l):=
    contDiff_mean_curve U (fun e=>(hU e).smooth) l
  have hF (l : Link 4 n) : ContDiff ℝ 2 (f l):=
    (contDiff_remainder s 2).comp (hM l)
  have hf (l : Link 4 n) : ∀ᶠt : ℝ in 𝓝 (0:ℝ),DifferentiableAt ℝ (f l) t:=
    Filter.Eventually.of_forall (fun t=>(hF l).differentiable (by norm_num) t)
  have hd (l : Link 4 n) : HasDerivAt (deriv (f l)) (deriv (deriv (f l)) 0) 0:=
    (hF l).differentiable_deriv_two.differentiableAt.hasDerivAt
  have hsum:=hasDerivAt_deriv_sum f (fun l=>deriv (deriv (f l)) 0) hf hd
  rw [hsum.deriv]
  have hlocal (l : Link 4 n) : |deriv (deriv (f l)) 0|≤
      (s+424)*(2048*ε)*∑ε : PathIndex,(pathBudget a l ε)^2 := by
    have hh:=remainder_path_second_le U a 0 hU hs l
      (SU2WilsonAveragedCurvature.norm_mean_ge_half (U 0) hε hε1 hcurv l)
    apply hh.trans
    have hdef:= (norm_defect_le_meanDefect (U 0) l).trans
      (SU2WilsonAveragedCurvature.meanDefect_le (U 0) hε hcurv l)
    apply mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdef (by linarith only [hs]))
      (sum_nonneg (fun _ _=>sq_nonneg _))
  calc
    _≤∑l : Link 4 n,|deriv (deriv (f l)) 0|:=abs_sum_le_sum_abs _ _
    _≤∑l : Link 4 n,(s+424)*(2048*ε)*∑ε : PathIndex,(pathBudget a l ε)^2:=
      sum_le_sum (fun l _=>hlocal l)
    _=(s+424)*(2048*ε)*(∑l : Link 4 n,∑ε : PathIndex,(pathBudget a l ε)^2):=
      (mul_sum ..).symm
    _≤(s+424)*(2048*ε)*(2056*MaxwellAveragedGap.mass a):=
      mul_le_mul_of_nonneg_left (sum_pathBudget_sq_le a)
        (mul_nonneg (by linarith only [hs]) (mul_nonneg (by norm_num) hε))
    _= _ :=by ring

/-- The beta-normalized error has size `C p² / beta` throughout the indicated coupling window. -/
lemma remainder_step_second_thermal {β₀ β p : ℝ} (hβ₀ : 0≤β₀) (hβ : 1≤β)
    (hwindow : β₀≤2*β) (hsmall : p^2/β≤1/4096) {n : ℕ}
    (U : ℝ → Field (doubleIndex n)) (a : Link 4 (doubleIndex n) → ℝ)
    (hU : ∀e,UnitCurveJet (fun t=>quaternion (U t e)) 0 (a e))
    (hcurv : ∀π : Plaquette 4 (doubleIndex n),
      potential (holonomy (fun i=>U 0 (linkAt π i)))≤p^2/β) :
    β⁻¹*|deriv (deriv (fun t=>∑l : Link 4 n,remainder (4*β₀) (mean (U t) l))) 0|≤
      (1819017216:ℝ)*(p^2/β)*MaxwellAveragedGap.mass a := by
  have hβpos : 0<β:=by linarith only [hβ]
  have hh:=remainder_step_second_small U a hU (s:=4*β₀) (ε:=p^2/β)
    (mul_nonneg (by norm_num) hβ₀) (div_nonneg (sq_nonneg p) hβpos.le) hsmall hcurv
  have hc : 4*β₀+424≤432*β:=by linarith only [hwindow,hβ]
  have hm:=MaxwellAveragedGap.mass_nonneg a
  calc
    _≤β⁻¹*(4210688*(4*β₀+424)*(p^2/β)*MaxwellAveragedGap.mass a):=
      mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hβpos.le)
    _≤β⁻¹*(4210688*(432*β)*(p^2/β)*MaxwellAveragedGap.mass a):=by
      gcongr
    _= _ :=by field_simp;ring


/-- A true link-geodesic second variation with all overlap and contact terms included. -/
lemma remainder_step_second_geodesic {n : ℕ} (U : Field (doubleIndex n))
    (A : Link 4 (doubleIndex n) → Vector) {s ε : ℝ} (hs : 0≤s)
    (hε : 0≤ε) (hε1 : ε≤1/4096)
    (hcurv : ∀p : Plaquette 4 (doubleIndex n),
      potential (holonomy (fun i=>U (linkAt p i)))≤ε) :
    |deriv (deriv (fun t=>∑l : Link 4 n,remainder s
      (mean (fun e=>linkGeodesic (U e) (A e) t) l))) 0|≤
      4210688*(s+424)*ε*(∑e : Link 4 (doubleIndex n),‖A e‖^2) := by
  have h:=remainder_step_second_small (fun t e=>linkGeodesic (U e) (A e) t)
    (fun e=>‖A e‖) (fun e=>unitCurveJet_linkGeodesic (U e) (A e) 0) hs hε hε1
    (by simpa only [linkGeodesic,zero_smul,expChart_zero,one_mul] using hcurv)
  simpa only [MaxwellAveragedGap.mass] using h


/-- The exact quadratic extraction leaves the existing Haar third radial derivative unchanged. -/
lemma radial_third_eq (s : ℝ) : deriv (deriv (deriv (radial s)))=
    deriv (deriv (deriv (radialRemainder s))) := by
  have he : deriv (deriv (radial s))=(fun r=>deriv (deriv (radialRemainder s)) r+coefficient s-s):=by
    funext r
    rw [(hasDerivAt_deriv_radial s r).deriv,(hasDerivAt_deriv_radialRemainder s r).deriv]
  rw [he]
  funext r
  have hh:=((WilsonCumulantVariance.SU2Radial.hasDerivAt_radialRemainder_second s r).add_const
    (coefficient s)).sub_const s
  rw [hh.deriv,(WilsonCumulantVariance.SU2Radial.hasDerivAt_radialRemainder_second s r).deriv]

lemma radial_fourth_eq (s : ℝ) : deriv (deriv (deriv (deriv (radial s))))=
    deriv (deriv (deriv (deriv (radialRemainder s)))) := by rw [radial_third_eq]

lemma radial_third_uniform {s r : ℝ} (hs : 0≤s) (hr : (1/2:ℝ)≤r) :
    |deriv (deriv (deriv (radial s))) r|≤8*WilsonCumulantVariance.SU2Radial.thermalThirdConstant := by
  rw [radial_third_eq]
  exact WilsonCumulantVariance.SU2Radial.abs_thirdDeriv_radialRemainder_uniform_le_half hs hr

/-- This is the radial fourth response; full link fourth responses also need coordinate contacts. -/
lemma radial_fourth_uniform {s r : ℝ} (hs : 0≤s) (hr : (1/2:ℝ)≤r) :
    |deriv (deriv (deriv (deriv (radial s)))) r|≤16*WilsonCumulantVariance.SU2Radial.thermalFourthConstant := by
  rw [radial_fourth_eq]
  exact WilsonCumulantVariance.SU2Radial.abs_fourthDeriv_radialRemainder_uniform_le_half hs hr

end Mettapedia.QuantumTheory.YangMills.WilsonFiniteKernelExtraction
