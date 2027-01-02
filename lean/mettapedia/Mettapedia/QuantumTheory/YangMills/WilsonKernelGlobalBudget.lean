import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedNormalizerExtraction
import Mathlib.Analysis.Convex.Deriv

/-!
# A curvature budget for the normalized kernel on the whole group

Convexity of the radial log partition gives
`radialRemainder s r ≤ kernelCorrection s * (1-r)` for every `0 ≤ r ≤ 1`.
The endpoint `r=0` is included, and its correction is exactly
`kernelCorrection s`. Thus no vanishing-center exclusion or volume-sized
constant is needed to compare the actual normalized kernel with its
classical soft cost.

The one-cell bound charges only the implementing paths' curvature
neighborhood. Summed over all links, the debit is at most
`1024 * kernelCorrection s * WilsonAction`. At the fixed calibration
`s=4*betaStart`, its coefficient relative to any
`betaStart/2 ≤ beta` is at most `69632/sqrt(betaStart)` for `betaStart≥1`.
Every kernel normalizer remains in the comparison.

These are actual nonlinear kernel estimates. They neither compare the
generated prior with the completed reference nor bound the normalized
collar integral. In particular, a value budget is not a nonflat Hessian
estimate, a connected activity norm or an iteration theorem.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset Set
open scoped Classical Quaternion Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonKernelGlobalBudget
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonCoordinates
open SU2WilsonAveragedKernel SU2WilsonAveragedBlock SU2WilsonAveragedClassical
open SU2WilsonAveragedHessian SU2WilsonAveragedNormalizer SU2WilsonAveragedNormalizerHessian
open SU2WilsonAveragedNormalizerExtraction
open SU2WilsonAveragedPaths SU2WilsonAveragedCurvature

lemma radialRemainder_zero (s : ℝ) : radialRemainder s 0=kernelCorrection s := by
  simp [radialRemainder,kernelCorrection,radialZ,Z,weight,pairing]

/-- The convexity assertion includes zero centers and needs no sign assumption on `s`. -/
lemma radialRemainder_convex (s : ℝ) : ConvexOn ℝ univ (radialRemainder s) := by
  apply convexOn_of_deriv2_nonneg' convex_univ
    (fun r _=>(hasDerivAt_radialRemainder s r).differentiableAt.differentiableWithinAt)
    (fun r _=>(hasDerivAt_deriv_radialRemainder s r).differentiableAt.differentiableWithinAt)
  intro r _
  change 0≤deriv (deriv (radialRemainder s)) r
  rw [(hasDerivAt_deriv_radialRemainder s r).deriv]
  exact mul_nonneg (sq_nonneg s) (radialVariance_nonneg _)

/-- The endpoint chord of the convex correction gives a whole-group bound. -/
theorem radialRemainder_le_chord {s r : ℝ} (hr : 0≤r) (hr1 : r≤1) :
    radialRemainder s r≤kernelCorrection s*(1-r) := by
  have h:=(radialRemainder_convex s).2 (mem_univ (0:ℝ)) (mem_univ (1:ℝ))
    (show 0≤1-r by linarith) hr (show (1-r)+r=1 by ring)
  rw [show radialRemainder s 1=0 by simp [radialRemainder]] at h
  simpa only [smul_eq_mul,mul_zero,zero_mul,mul_one,zero_add,radialRemainder_zero,
    add_zero,mul_comm] using h

/-- A local, physical bound; the quaternion mean may be zero. -/
theorem normalizer_local {n : ℕ} {s : ℝ} (hs : 0≤s)
    (U : Field (doubleIndex n)) (l : Link 4 n) :
    0≤radialRemainder s ‖mean U l‖ ∧
      radialRemainder s ‖mean U l‖≤256*kernelCorrection s*neighborhoodAction U l := by
  refine ⟨radialRemainder_nonneg hs (norm_mean_le U l),?_⟩
  have h:=mul_le_mul_of_nonneg_left (normDefect_local U l) (kernelCorrection_nonneg hs)
  exact (radialRemainder_le_chord (norm_nonneg _) (norm_mean_le U l)).trans
    (h.trans_eq (by ring))

/-- Selected links retain their individual curvature neighborhoods and multiplicities. -/
theorem normalizer_selected {n : ℕ} {s : ℝ} (hs : 0≤s)
    (L : Finset (Link 4 n)) (U : Field (doubleIndex n)) :
    (∑l∈L,radialRemainder s ‖mean U l‖)≤
      256*kernelCorrection s*(∑l∈L,neighborhoodAction U l) := by
  simpa only [mul_sum] using sum_le_sum (fun l (_ : l∈L)=>(normalizer_local hs U l).2)

/-- The global overlap bound is sharper than counting all local neighborhoods. -/
theorem normalizer_global {n : ℕ} {s : ℝ} (hs : 0≤s) (U : Field (doubleIndex n)) :
    (∑l : Link 4 n,radialRemainder s ‖mean U l‖)≤
      1024*kernelCorrection s*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U := by
  calc
    _≤∑l : Link 4 n,kernelCorrection s*meanDefect U l:=sum_le_sum (fun l _=>
      (radialRemainder_le_chord (norm_nonneg _) (norm_mean_le U l)).trans
        (mul_le_mul_of_nonneg_left (norm_defect_le_meanDefect U l) (kernelCorrection_nonneg hs)))
    _=kernelCorrection s*∑l : Link 4 n,meanDefect U l:=(mul_sum ..).symm
    _≤_:=by nlinarith only [mul_le_mul_of_nonneg_left (sum_meanDefect_le U) (kernelCorrection_nonneg hs)]

/-- A short path mean has a fixed local physical-curvature witness. -/
theorem short_mean_witness {n : ℕ} (U : Field (doubleIndex n)) (l : Link 4 n)
    (hl : ‖mean U l‖<1/2) : (1/512:ℝ)<neighborhoodAction U l := by
  linarith only [normDefect_local U l,hl]

/-- The width-dependent debit occurs only at short centers. -/
theorem normalizer_split {n : ℕ} {s : ℝ} (hs : 0≤s)
    (L : Finset (Link 4 n)) (U : Field (doubleIndex n)) :
    (∑l∈L,radialRemainder s ‖mean U l‖)≤
      16*(∑l∈L,meanDefect U l)+
        kernelCorrection s*((L.filter (fun l=>‖mean U l‖<1/2)).card:ℝ) := by
  have hl (l : Link 4 n) : radialRemainder s ‖mean U l‖≤
      16*meanDefect U l+(if ‖mean U l‖<1/2 then kernelCorrection s else 0) := by
    split_ifs with h
    · have hh:=(radialRemainder_le_chord (norm_nonneg _) (norm_mean_le U l)).trans
        (mul_le_of_le_one_right (kernelCorrection_nonneg hs) (by linarith [norm_nonneg (mean U l)]))
      linarith only [hh,meanDefect_nonneg U l]
    · have hh:=(radialRemainder_le hs (by linarith only [h]) (norm_mean_le U l)).trans
        (mul_le_mul_of_nonneg_left (norm_defect_le_meanDefect U l) (by norm_num : (0:ℝ)≤16))
      linarith only [hh]
  have he : (∑l∈L,if ‖mean U l‖<1/2 then kernelCorrection s else 0)=
      kernelCorrection s*((L.filter (fun l=>‖mean U l‖<1/2)).card:ℝ) := by
    rw [←sum_filter]
    simp only [sum_const,nsmul_eq_mul,mul_comm]
  have h:=sum_le_sum (fun l (_ : l∈L)=>hl l)
  simpa only [sum_add_distrib,←mul_sum,he] using h

/-- The regular contribution stays independent of width; the exceptional count is explicit. -/
theorem normalizer_global_split {n : ℕ} {s : ℝ} (hs : 0≤s) (U : Field (doubleIndex n)) :
    (∑l : Link 4 n,radialRemainder s ‖mean U l‖)≤
      16384*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U+
        kernelCorrection s*((univ.filter (fun l : Link 4 n=>‖mean U l‖<1/2)).card:ℝ) := by
  have h:=normalizer_split hs univ U
  have ha:=sum_meanDefect_le U
  nlinarith only [h,ha]

/-- The exceptional normalizer price is logarithmic, not proportional to beta. -/
theorem normalizer_global_log {n : ℕ} {s : ℝ} (hs : 1≤s) (U : Field (doubleIndex n)) :
    (∑l : Link 4 n,radialRemainder s ‖mean U l‖)≤
      16384*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U+
        (2+8*Real.log s)*((univ.filter (fun l : Link 4 n=>‖mean U l‖<1/2)).card:ℝ) := by
  have h:=normalizer_global_split (show 0≤s by linarith only [hs]) U
  have he:=mul_le_mul_of_nonneg_right (kernelCorrection_le_log hs)
    (show (0:ℝ)≤((univ.filter (fun l : Link 4 n=>‖mean U l‖<1/2)).card:ℝ) from Nat.cast_nonneg _)
  linarith only [h,he]

/-- Exact normalization changes the classical cost by a curvature debit, on the whole group. -/
theorem jointCost_global {n : ℕ} {β α : ℝ} (hs : 0≤α*β)
    (V : Field n) (U : Field (doubleIndex n)) :
    0≤jointCost β α V U-β*classicalAction α V U ∧
      jointCost β α V U-β*classicalAction α V U≤
        1024*kernelCorrection (α*β)*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U := by
  rw [jointCost_sub_classicalAction]
  exact ⟨sum_nonneg (fun l _=>radialRemainder_nonneg hs (norm_mean_le U l)),normalizer_global hs U⟩

/-- There is no additive entropy charge for a good cell. -/
theorem relativeKernelCost_local {n : ℕ} {s : ℝ} (hs : 0≤s)
    (V : Field n) (U : Field (doubleIndex n)) (l : Link 4 n) :
    s*softGap V U l≤relativeKernelCost s (mean U l) (V l) ∧
      relativeKernelCost s (mean U l) (V l)≤
        s*softGap V U l+256*kernelCorrection s*neighborhoodAction U l := by
  rw [relativeKernelCost_eq]
  simp only [softGap]
  constructor <;> linarith only [(normalizer_local hs U l).1,(normalizer_local hs U l).2]

/-- The aligned peak is explicit; neither it nor the field-dependent normalizer is dropped. -/
lemma relative_kernel (s : ℝ) (q : ℍ) (v : SU2) :
    rho s q v/rho s 1 1=Real.exp (-relativeKernelCost s q v) := by
  calc
    _=Real.exp (Real.log (rho s q v)-Real.log (rho s 1 1)):=by
      rw [Real.exp_sub,Real.exp_log (rho_pos _ _ _),Real.exp_log (rho_pos _ _ _)]
    _= _:=by congr 1;unfold relativeKernelCost;abel

/-- A selected kernel is squeezed by physical curvature, including at a zero path mean. -/
theorem relative_kernel_bounds {n : ℕ} {s : ℝ} (hs : 0≤s)
    (V : Field n) (U : Field (doubleIndex n)) (l : Link 4 n) :
    Real.exp (-s*softGap V U l-256*kernelCorrection s*neighborhoodAction U l)≤
        rho s (mean U l) (V l)/rho s 1 1 ∧
      rho s (mean U l) (V l)/rho s 1 1≤Real.exp (-s*softGap V U l) := by
  rw [relative_kernel]
  have h:=relativeKernelCost_local hs V U l
  constructor <;> apply Real.exp_le_exp.mpr <;> linarith only [h.1,h.2]

/-- Arbitrary selected links keep their neighborhoods and the exact peak-normalized product. -/
theorem selected_kernel_bounds {n : ℕ} {s : ℝ} (hs : 0≤s)
    (L : Finset (Link 4 n)) (V : Field n) (U : Field (doubleIndex n)) :
    Real.exp (-s*(∑l∈L,softGap V U l)-
        256*kernelCorrection s*(∑l∈L,neighborhoodAction U l))≤
      (∏l∈L,rho s (mean U l) (V l)/rho s 1 1) ∧
      (∏l∈L,rho s (mean U l) (V l)/rho s 1 1)≤Real.exp (-s*(∑l∈L,softGap V U l)) := by
  have h:=prod_le_prod₀ (fun l (_ : l∈L)=>(Real.exp_pos
    (-s*softGap V U l-256*kernelCorrection s*neighborhoodAction U l)).le)
    (fun l (_ : l∈L)=>(relative_kernel_bounds hs V U l).1)
  have h':=prod_le_prod₀ (fun l (_ : l∈L)=>(div_pos (rho_pos _ _ _) (rho_pos _ _ _)).le)
    (fun l (_ : l∈L)=>(relative_kernel_bounds hs V U l).2)
  constructor
  · simpa only [←Real.exp_sum,sum_sub_distrib,←mul_sum] using h
  · simpa only [←Real.exp_sum,←mul_sum] using h'

/-- The fixed-width calibration is chosen before the volume, depth or fields. -/
lemma fixed_width_coefficient {βStart β : ℝ} (hStart : 1≤βStart) (hβ : βStart/2≤β) :
    1024*kernelCorrection (4*βStart)≤(69632/Real.sqrt βStart)*β := by
  have h0 : 0<βStart:=lt_of_lt_of_le (by norm_num) hStart
  have hr : 0<Real.sqrt βStart:=Real.sqrt_pos.mpr h0
  have hr1 : 1≤Real.sqrt βStart:=by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hStart
  have hs : Real.sqrt (4*βStart)=2*Real.sqrt βStart:=by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
    norm_num
  have hc:=kernelCorrection_le_sqrt (show 0≤4*βStart by positivity)
  rw [hs] at hc
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hr).mpr
  have hq:=Real.sq_sqrt h0.le
  have hc' : kernelCorrection (4*βStart)≤34*Real.sqrt βStart:=by linarith only [hc,hr1]
  have hh : 1024*kernelCorrection (4*βStart)*Real.sqrt βStart≤69632*β:=by
    nlinarith only [mul_le_mul_of_nonneg_right hc' hr.le,hq,hβ]
  exact hh

/-- Selected normalizers retain only their local path neighborhoods. -/
theorem fixed_width_selected {n : ℕ} {βStart β : ℝ}
    (hStart : 1≤βStart) (hβ : βStart/2≤β)
    (L : Finset (Link 4 n)) (U : Field (doubleIndex n)) :
    (∑l∈L,radialRemainder (4*βStart) ‖mean U l‖)≤
      (17408/Real.sqrt βStart)*β*(∑l∈L,neighborhoodAction U l) := by
  have hs : 0≤4*βStart:=by linarith only [hStart]
  have h:=fixed_width_coefficient hStart hβ
  have hc : 256*kernelCorrection (4*βStart)≤(17408/Real.sqrt βStart)*β:=by
    simp only [div_eq_mul_inv] at h ⊢
    nlinarith only [h]
  exact (normalizer_selected hs L U).trans (mul_le_mul_of_nonneg_right hc
    (sum_nonneg (fun l _=>neighborhoodAction_nonneg U l)))

/-- No chart restriction, volume term or restriction on the retained field occurs. -/
theorem fixed_width_jointCost {n : ℕ} {βStart β : ℝ}
    (hStart : 1≤βStart) (hβ : βStart/2≤β)
    (V : Field n) (U : Field (doubleIndex n)) :
    0≤jointCost β (4*βStart/β) V U-β*classicalAction (4*βStart/β) V U ∧
      jointCost β (4*βStart/β) V U-β*classicalAction (4*βStart/β) V U≤
        (69632/Real.sqrt βStart)*β*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U := by
  have hβ0 : 0<β:=by linarith only [hStart,hβ]
  have he : (4*βStart/β)*β=4*βStart:=div_mul_cancel₀ _ hβ0.ne'
  have hs : 0≤(4*βStart/β)*β:=by rw [he];linarith only [hStart]
  have h:=jointCost_global hs V U
  rw [he] at h
  refine ⟨h.1,h.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (fixed_width_coefficient hStart hβ)
    (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ U)

/-- An explicit relative value budget is chosen before any lattice or field. -/
theorem fixed_width_small {ε βStart β : ℝ} (hε : 0<ε)
    (hStart : max 1 ((69632/ε)^2)≤βStart) (hβ : βStart/2≤β)
    (n : ℕ) (V : Field n) (U : Field (doubleIndex n)) :
    jointCost β (4*βStart/β) V U-β*classicalAction (4*βStart/β) V U≤
      ε*β*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U := by
  have h1 : 1≤βStart:=(le_max_left _ _).trans hStart
  have hq : (69632/ε)^2≤βStart:=(le_max_right _ _).trans hStart
  have hr : 0<Real.sqrt βStart:=Real.sqrt_pos.mpr (by linarith only [h1])
  have hl : 69632/ε≤Real.sqrt βStart:=by
    simpa only [Real.sqrt_sq (by positivity : (0:ℝ)≤69632/ε)] using Real.sqrt_le_sqrt hq
  have hc : 69632/Real.sqrt βStart≤ε:=by
    apply (div_le_iff₀ hr).mpr
    simpa only [mul_comm] using (div_le_iff₀ hε).mp hl
  have hβ0 : 0≤β:=by linarith only [h1,hβ]
  exact (fixed_width_jointCost h1 hβ V U).2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hβ0)
      (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ U))

end Mettapedia.QuantumTheory.YangMills.WilsonKernelGlobalBudget
