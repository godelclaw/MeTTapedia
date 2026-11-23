/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonKernelConditionalCoercivity
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedNormalizerHessian
import Mettapedia.QuantumTheory.YangMills.WilsonRootNoiseBirth
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentWard
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGauge

/-!
# The outgoing penalty on a coherent Wilson gauge rotation

A subset of retained sites with no adjacent pair defines a current cut.
Rotate every site in its lifted cells by the same SU(2) element, starting
from the canonical reference of the retained field. The incoming center
has norm at most eight times the number of outgoing crossings. The exact
outgoing cost contributes that number of unit centers. Adding them
reduces the largest coherent log gain to at most eight ninths of the
incoming angular defect. Averaging this rotation under the actual older
Haar law bounds the optimized gain's exponential moment by nine to the
eighth power, including any invariant old source.

For a single retained site, select the supports of its eight incident
outgoing means, at most 256 current roots. The whole complement and all
earlier levels retain their Haar integrals. A change of variables gives
the exact marked selected cost increase 32 * beta * potential g at
width 4 * beta, for arbitrary retained fields and every finite earlier
Wilson prefix. The complete integer winding source cancels from the
difference of these costs. On the selected logarithmic ray the group
density gives 32 * beta * ‖a‖^2 and Haar adds its exact selected contact.

These statements control the coherent rotation. Independent variations
of cut coordinates and general selected complementary variances still
require a physical estimate.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open MeasureTheory Finset
open scoped Classical Quaternion InnerProductSpace Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonKernelGaugeOrbit
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel SU2WilsonAveragedClassical
open SU2WilsonAveragedHessian SU2WilsonAveragedNormalizerHessian
open SU2WilsonBlockIntegration (potential)
open SU2WilsonBlockIntegration.Thermal (laplace laplace_le_ratio_pow_mul)

theorem orbit_factor (s c : ℝ) (q : ℍ) :
    (∫g : SU2, Real.exp (-s*(c-pairing g q))) =
      Real.exp (-s*(c-‖q‖))*laplace (s*‖q‖) := by
  have h (b : ℝ) : laplace b = Real.exp (-b)*Z b 1 := by
    unfold laplace Z
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with g
    simp only [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,
      ←pairing_one,weight,ContinuousMap.coe_mk,←Real.exp_add]
    congr 1
    ring
  have hq : Z s q=Z (s*‖q‖) 1 := by
    rw [Z_eq_radial]
    exact (radialZ_scale s ‖q‖).trans (by simp [radialZ])
  have he (g : SU2) : Real.exp (-s*(c-pairing g q)) =
      Real.exp (-s*c)*weight s q g := by
    simp only [weight,ContinuousMap.coe_mk,←Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_const_mul,←Z,hq,h,←mul_assoc,←Real.exp_add]
  congr 2
  ring

theorem orbit_fractional (s c t : ℝ) (hs : 0<s) (ht : 0≤t) (ht' : t<1) (q : ℍ) :
    (∫g : SU2, Real.exp (-((1-t)*s)*(c-pairing g q)))≤
      ((1-t)⁻¹)^8*Real.exp (t*s*(c-‖q‖))*
        ∫g : SU2, Real.exp (-s*(c-pairing g q)) := by
  have ha : 0<1-t := by linarith
  have hnorm : (1-t)*s*‖q‖≤s*‖q‖ := by
    have h := mul_nonneg (mul_nonneg ht hs.le) (norm_nonneg q)
    linarith only [h]
  have hl : laplace ((1-t)*s*‖q‖)≤((1-t)⁻¹)^8*laplace (s*‖q‖) := by
    by_cases hzero : q=0
    · simp only [hzero,norm_zero,mul_zero]
      apply le_mul_of_one_le_left (SU2WilsonBlockIntegration.Thermal.laplace_pos 0).le
      apply one_le_pow₀
      exact (one_le_inv₀ ha).mpr (by linarith)
    · have hb : 0<(1-t)*s*‖q‖ := mul_pos (mul_pos ha hs) (norm_pos_iff.mpr hzero)
      have he : s*‖q‖/((1-t)*s*‖q‖)=(1-t)⁻¹ := by
        field_simp [ha.ne',hs.ne',(norm_pos_iff.mpr hzero).ne']
      rw [←he]
      exact laplace_le_ratio_pow_mul hb hnorm
  rw [orbit_factor,orbit_factor]
  refine (mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le).trans_eq ?_
  have he : Real.exp (-((1-t)*s)*(c-‖q‖)) =
      Real.exp (t*s*(c-‖q‖))*Real.exp (-s*(c-‖q‖)) := by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [he]
  ring


/-- The outgoing pinning pays a strict fraction of the coherent incoming
angle even when the incoming mean has arbitrary direction. -/
theorem addedPinning_alignment_le (q : ℍ) {b : ℝ} (hb : 0 ≤ b) (hq : ‖q‖ ≤ 8*b) :
    ‖q+b • (1:ℍ)‖-pairing 1 (q+b • (1:ℍ))≤(8/9:ℝ)*(‖q‖-pairing 1 q) := by
  by_cases hb0 : b=0
  · have hq0 : q=0 := norm_le_zero_iff.mp (by rw [hb0,mul_zero] at hq; exact hq)
    simp [hq0,hb0,pairing]
  have hb' : 0<b := lt_of_le_of_ne hb (Ne.symm hb0)
  let r := ‖q‖
  let R := ‖q+b • (1:ℍ)‖
  have ha : R≤r+b := (norm_add_le _ _).trans_eq
    (by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hb,norm_one,mul_one])
  have hv : ⟪q,(1:ℍ)⟫_ℝ=pairing 1 q := by rw [real_inner_comm];simp only [pairing,quaternion_one]
  have hsq : R^2=r^2+b^2+2*b*pairing 1 q := by
    dsimp only [r,R]
    rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg hb,norm_one,mul_one,
      inner_smul_right,hv]
    ring
  have hdir : pairing 1 (q+b • (1:ℍ))=pairing 1 q+b := by
    simp only [pairing,quaternion_one,inner_add_right,inner_smul_right,
      real_inner_self_eq_norm_sq,norm_one,one_pow,mul_one]
  have hz : 0≤r+b-R := sub_nonneg.mpr ha
  have hprod := mul_le_mul_of_nonneg_left
    (show r+b+R≤18*b by linarith only [ha,hq]) hz
  rw [hdir]
  apply (mul_le_mul_iff_right₀ hb').mp
  change b*(R-(pairing 1 q+b))≤b*((8/9:ℝ)*(r-pairing 1 q))
  nlinarith only [hprod,hsq]

open StrongCouplingCrossing hiding potential
open WilsonDyadicGeometry SU2WilsonAveragedBlock
open WilsonBlockGauge (referenceLift referenceLift_gaugeAct)
open WilsonMaxwellBlock (lowerSite parity lowerSite_add_step lowerSite_doubleSite
  embed_corner_lowerSite embed_corner_parity)
open MaxwellAveragedBlock (cellPoint Cell)
open SU2WilsonAveragedPaths (mean mean_gauge norm_mean_le)
open SU2WilsonAveragedRooted (mean_referenceLift rootedSection rootedSection_one)
open SU2WilsonAveragedLinearization (quaternion_inv_star)
open WilsonRegionalMinimum (log_rho_eq)

def regionGauge {m : ℕ} (D : Set (Site 4 m)) (g : SU2) (x : Site 4 m) : SU2 :=
  if x∈D then g else 1

def liftedRegion {n : ℕ} (D : Set (Site 4 n)) : Set (Site 4 (doubleIndex n)) :=
  lowerSite ⁻¹' D

def crosses {m : ℕ} (D : Set (Site 4 m)) (l : Link 4 m) : Prop :=
  ¬ (l.1∈D ↔ l.1+step l.2∈D)

def cutSize {m : ℕ} (D : Set (Site 4 m)) : ℝ :=
  ∑l : Link 4 m, if crosses D l then 1 else 0

lemma cutSize_nonneg {m : ℕ} (D : Set (Site 4 m)) : 0≤cutSize D :=
  sum_nonneg (fun _ _=>by split_ifs <;> norm_num)

lemma regionGauge_one {m : ℕ} (D : Set (Site 4 m)) : regionGauge D (1:SU2)=1 := by
  funext x
  simp [regionGauge]

lemma noBoth_singleton {n : ℕ} (x : Site 4 n) :
    ∀l : Link 4 n, l.1∈({x}:Set (Site 4 n)) → l.1+step l.2∉({x}:Set (Site 4 n)) := by
  intro l a b
  simp only [Set.mem_singleton_iff] at a b
  have he : step (n:=n) l.2=0 := add_left_cancel (by simpa only [add_zero,a] using b)
  have hmod : (1 : ZMod (n+3)) = 0 := by
    simpa only [step,ite_true,Pi.zero_apply] using congrFun he l.2
  let _ : Fact (1<n+3) := ⟨by omega⟩
  exact one_ne_zero hmod

private lemma lift_cross_iff {n : ℕ} (D : Set (Site 4 n)) (l : Link 4 (doubleIndex n)) :
    crosses (liftedRegion D) l ↔ parity l.1 l.2=1 ∧ crosses D (lowerSite l.1,l.2) := by
  by_cases h : parity l.1 l.2=1 <;>
    simp [crosses,liftedRegion,Set.mem_preimage,lowerSite_add_step,h]

private lemma count_half (μ : Fin 4) : (∑η : Cell 4, if η μ=1 then (1:ℝ) else 0) = 8 := by
  have h : (∑η : Cell 4, if η μ=1 then (1:ℕ) else 0) = 8 := by
    fin_cases μ <;> decide
  exact_mod_cast h

theorem cutSize_lifted {n : ℕ} (D : Set (Site 4 n)) :
    cutSize (liftedRegion D)=8*cutSize D := by
  unfold cutSize
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  rw [←MaxwellAveragedBlock.sum_cells
    (fun x=>∑ μ : Fin 4, if crosses (liftedRegion D) (x,μ) then (1:ℝ) else 0)]
  simp only [lift_cross_iff,←MaxwellAveragedGap.embed_corner_eq_cellPoint,
    embed_corner_lowerSite,embed_corner_parity]
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [mul_sum,sum_comm]
  apply sum_congr rfl
  intro μ _
  by_cases h : crosses D (x,μ)
  · simp only [h,and_true,ite_true,mul_one,count_half]
  · simp only [h,and_false,ite_false,sum_const_zero,mul_zero]

private lemma reference_inside {n : ℕ} (D : Set (Site 4 n))
    (hD : ∀l : Link 4 n,l.1∈D→l.1+step l.2∉D) (V : Field n)
    (l : Link 4 (doubleIndex n))
    (h₁ : l.1∈liftedRegion D) (h₂ : l.1+step l.2∈liftedRegion D) :
    referenceLift V l=1 := by
  have h : parity l.1 l.2≠1 := by
    intro h
    apply hD (lowerSite l.1,l.2) h₁
    change lowerSite (l.1+step l.2)∈D at h₂
    simpa only [lowerSite_add_step,h,ite_true] using h₂
  simp [referenceLift,h]

private lemma pairing_outward (R h : SU2) (M : ℍ) :
    pairing (h*R) M=pairing h (M*quaternion R⁻¹) := by
  simpa only [one_mul,inv_inv,frame_apply,quaternion_one,mul_assoc,←quaternion_mul,
    inv_mul_cancel,mul_one] using (pairing_frame (1:SU2) R⁻¹ h (M*quaternion R⁻¹))

private lemma pairing_conjugate (h : SU2) (M : ℍ) :
    pairing h⁻¹ M=pairing h (star M) := by
  simp only [pairing_eq_re,quaternion_inv_star,star_star,Quaternion.re_mul]
  simp only [Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star]
  ring

private lemma pairing_inward (R h : SU2) (M : ℍ) :
    pairing (R*h⁻¹) M=pairing h (star (quaternion R⁻¹*M)) := by
  have h' := pairing_frame R (1:SU2) h⁻¹ (quaternion R⁻¹*M)
  simpa only [inv_one,mul_one,frame_apply,quaternion_one,←mul_assoc,←quaternion_mul,
    mul_inv_cancel,one_mul,pairing_conjugate] using h'

private lemma pairing_one_left (h : SU2) (M : ℍ) :
    pairing 1 (quaternion h*M)=pairing h⁻¹ M := by
  simpa only [inv_one,mul_one,frame_apply,quaternion_one,mul_inv_cancel] using
    (pairing_frame h (1:SU2) h⁻¹ M)

def boundaryCenterRow {m : ℕ} (D : Set (Site 4 m)) (R : Field m) (M : Link 4 m→ℍ)
    (l : Link 4 m) : ℍ :=
  if l.1∈D then
    if l.1+step l.2∈D then 0 else M l*quaternion (R l)⁻¹
  else if l.1+step l.2∈D then star (quaternion (R l)⁻¹*M l) else 0

private lemma boundaryCenterRow_norm {m : ℕ} (D : Set (Site 4 m)) (R : Field m) (M : Link 4 m→ℍ)
    (l : Link 4 m) (hM : ‖M l‖≤1) :
    ‖boundaryCenterRow D R M l‖≤(if crosses D l then 1 else 0) := by
  by_cases hl : l.1∈D <;> by_cases hr : l.1+step l.2∈D <;>
    simp [boundaryCenterRow,crosses,hl,hr,norm_mul,norm_quaternion,hM]

private lemma pairing_regionGauge_difference {m : ℕ} (D : Set (Site 4 m))
    (R : Field m) (M : Link 4 m→ℍ) (g : SU2) (l : Link 4 m)
    (hR : l.1∈D→l.1+step l.2∈D→R l=1) :
    pairing (gaugeAct (regionGauge D g) R l) (M l)-pairing (R l) (M l)=
      pairing g (boundaryCenterRow D R M l)-pairing 1 (boundaryCenterRow D R M l) := by
  by_cases hl : l.1∈D <;> by_cases hr : l.1+step l.2∈D
  · simp [WilsonDyadicGeometry.gaugeAct,regionGauge,hl,hr,boundaryCenterRow,hR hl hr,pairing]
  · have h := pairing_outward (R l) (1:SU2) (M l)
    simp only [one_mul] at h
    simp only [WilsonDyadicGeometry.gaugeAct,regionGauge,hl,hr,ite_true,ite_false,boundaryCenterRow,inv_one,mul_one]
    rw [pairing_outward,h]
  · have h := pairing_inward (R l) (1:SU2) (M l)
    simp only [inv_one,mul_one] at h
    simp only [WilsonDyadicGeometry.gaugeAct,regionGauge,hl,hr,ite_true,ite_false,boundaryCenterRow,one_mul]
    rw [pairing_inward,h]
  · simp [WilsonDyadicGeometry.gaugeAct,regionGauge,hl,hr,boundaryCenterRow,pairing]

private lemma pairing_sum {ι : Type*} (L : Finset ι) (g : SU2) (a : ι→ℍ) :
    pairing g (∑l∈L,a l)=∑l∈L,pairing g (a l) := by
  simp only [pairing,inner_sum]


/-- Rotate all sites in the chosen retained cells by the same group element,
then apply the existing reference lift. -/
def rotatedReference (n : ℕ) (D : Set (Site 4 n)) (V : Field n) (g : SU2) :
    Field (doubleIndex n) :=
  referenceLift (WilsonDyadicGeometry.gaugeAct (regionGauge D g) V)

lemma rotatedReference_one (n : ℕ) (D : Set (Site 4 n)) (V : Field n) :
    rotatedReference n D V 1=referenceLift V := by
  rw [rotatedReference,regionGauge_one]
  congr 1
  funext l
  simp [WilsonDyadicGeometry.gaugeAct]

lemma rotatedReference_eq_gauge (n : ℕ) (D : Set (Site 4 n)) (V : Field n) (g : SU2) :
    rotatedReference n D V g=
      WilsonDyadicGeometry.gaugeAct (regionGauge (liftedRegion D) g) (referenceLift V) := by
  rw [rotatedReference,referenceLift_gaugeAct]
  rfl

/-- This coherent composition keeps both exact normalized kernels. -/
def rotationKernel (n : ℕ) (s : ℝ) (D : Set (Site 4 n)) (V : Field n)
    (g : SU2) (X : Field (doubleIndex (doubleIndex n))) : ℝ :=
  SU2WilsonAveragedBlock.density (doubleIndex n) s (rotatedReference n D V g,X)*
    SU2WilsonAveragedBlock.density n s (V,rotatedReference n D V g)

lemma rotationKernel_pos (n : ℕ) (s : ℝ) (D : Set (Site 4 n)) (V : Field n)
    (g : SU2) (X : Field (doubleIndex (doubleIndex n))) : 0<rotationKernel n s D V g X :=
  mul_pos (density_pos _ _ _) (density_pos _ _ _)

/-- The orientation is taken from inside the rotated region to its complement.
It is fixed before the earlier Haar field is integrated. -/
def boundaryCenter (n : ℕ) (D : Set (Site 4 n)) (V : Field n)
    (X : Field (doubleIndex (doubleIndex n))) : ℍ :=
  ∑e : Link 4 (doubleIndex n),boundaryCenterRow (liftedRegion D) (referenceLift V) (mean X) e

@[fun_prop] lemma continuous_boundaryCenter (n : ℕ) (D : Set (Site 4 n)) (V : Field n) :
    Continuous (boundaryCenter n D V) := by
  unfold boundaryCenter
  apply continuous_finsetSum
  intro l _
  unfold boundaryCenterRow
  split_ifs <;> fun_prop

lemma boundaryCenter_norm_le (n : ℕ) (D : Set (Site 4 n)) (V : Field n)
    (X : Field (doubleIndex (doubleIndex n))) : ‖boundaryCenter n D V X‖≤8*cutSize D := by
  rw [←cutSize_lifted]
  unfold boundaryCenter cutSize
  apply (norm_sum_le _ _).trans
  exact sum_le_sum (fun l _=>boundaryCenterRow_norm _ _ _ l (norm_mean_le X l))

private lemma log_density (m : ℕ) (s : ℝ) (U : Field m) (X : Field (doubleIndex m)) :
    Real.log (density m s (U,X)) =
      ∑l : Link 4 m,(s*pairing (U l) (mean X l)-Real.log (Z s (mean X l))) := by
  change Real.log (∏l, rho s (mean X l) (U l))=_
  rw [Real.log_prod (fun l _ => (rho_pos s (mean X l) (U l)).ne')]
  simp only [log_rho_eq]

private lemma log_incoming_rotation (n : ℕ) (s : ℝ) (D : Set (Site 4 n))
    (hD : ∀l : Link 4 n,l.1∈D→l.1+step l.2∉D) (V : Field n) (g : SU2)
    (X : Field (doubleIndex (doubleIndex n))) :
    Real.log (density (doubleIndex n) s (rotatedReference n D V g,X))-
      Real.log (density (doubleIndex n) s (referenceLift V,X))=
    s*(pairing g (boundaryCenter n D V X)-pairing 1 (boundaryCenter n D V X)) := by
  rw [log_density,log_density,←sum_sub_distrib,rotatedReference_eq_gauge]
  unfold boundaryCenter
  rw [pairing_sum,pairing_sum,←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro l _
  have hp := pairing_regionGauge_difference (liftedRegion D) (referenceLift V) (mean X) g l
    (reference_inside D hD V l)
  linarith only [congrArg (s*·) hp]

private lemma pairing_one_one : pairing 1 (1:ℍ)=1 := by
  simp [pairing,quaternion_one]

private lemma boundaryCenterRow_self {n : ℕ} (D : Set (Site 4 n)) (V : Field n) (l : Link 4 n) :
    boundaryCenterRow D V (fun e=>quaternion (V e)) l=
      (if crosses D l then 1 else 0) := by
  have hU : quaternion (V l) ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_quaternion];norm_num)
  have h₁ := mul_inv_cancel₀ hU
  have h₂ := inv_mul_cancel₀ hU
  by_cases hl : l.1∈D <;> by_cases hr : l.1+step l.2∈D <;>
    simp [boundaryCenterRow,crosses,hl,hr,h₁,h₂]

private lemma log_outgoing_rotation (n : ℕ) (s : ℝ) (D : Set (Site 4 n))
    (hD : ∀l : Link 4 n,l.1∈D→l.1+step l.2∉D) (V : Field n) (g : SU2) :
    Real.log (density n s (V,rotatedReference n D V g))-
      Real.log (density n s (V,referenceLift V))=
        s*(cutSize D*(pairing g (1:ℍ)-1)) := by
  unfold rotatedReference
  rw [log_density,log_density,←sum_sub_distrib]
  simp_rw [mean_referenceLift]
  have hZ (u : SU2) : Z s (quaternion u)=Z s 1 := by rw [Z_eq_radial,norm_quaternion,one_smul]
  simp only [hZ]
  unfold cutSize
  rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro l _
  have h₁ : pairing (V l) (quaternion (WilsonDyadicGeometry.gaugeAct (regionGauge D g) V l)) =
      pairing (WilsonDyadicGeometry.gaugeAct (regionGauge D g) V l) (quaternion (V l)) := by
    simp only [pairing,real_inner_comm]
  have h₂ := pairing_regionGauge_difference D V (fun e=>quaternion (V e)) g l
    (fun hl hr=>(hD l hl hr).elim)
  rw [boundaryCenterRow_self] at h₂
  rw [h₁]
  by_cases hl : crosses D l
  · simp only [hl,ite_true,one_mul,pairing_one_one] at h₂ ⊢
    linarith only [congrArg (s*·) h₂]
  · simp only [hl,ite_false,pairing,inner_zero_right] at h₂
    simp only [hl,ite_false,zero_mul,pairing]
    linarith only [congrArg (s*·) h₂]

private lemma pairing_add_pinning (g : SU2) (q : ℍ) (b : ℝ) :
    pairing g (q+b • (1:ℍ))=pairing g q+b*pairing g (1:ℍ) := by
  simp only [pairing,inner_add_right,inner_smul_right]

/-- The exact log ratio on the rigid orbit is a linear pairing on SU(2),
with a nonzero pinning term from every outgoing crossing. -/
theorem rotationKernel_log_ratio (n : ℕ) (s : ℝ) (D : Set (Site 4 n))
    (hD : ∀l : Link 4 n,l.1∈D→l.1+step l.2∉D) (V : Field n)
    (g : SU2) (X : Field (doubleIndex (doubleIndex n))) :
    Real.log (rotationKernel n s D V g X)-Real.log (rotationKernel n s D V 1 X)=
      s*(pairing g (boundaryCenter n D V X+cutSize D • (1:ℍ))-
        pairing 1 (boundaryCenter n D V X+cutSize D • (1:ℍ))) := by
  unfold rotationKernel
  rw [rotatedReference_one]
  rw [Real.log_mul (density_pos _ _ _).ne' (density_pos _ _ _).ne',
    Real.log_mul (density_pos _ _ _).ne' (density_pos _ _ _).ne']
  simp only [pairing_add_pinning,pairing_one_one,mul_one]
  linarith only [log_incoming_rotation n s D hD V g X,log_outgoing_rotation n s D hD V g]

private lemma exists_pairing_norm (q : ℍ) : ∃g : SU2,pairing g q=‖q‖ := by
  by_cases hq : q=0
  · exact ⟨1,by simp [hq,pairing]⟩
  have hq₀ : 0<‖q‖ := norm_pos_iff.mpr hq
  let w : Metric.sphere (0:ℍ) 1 := ⟨‖q‖⁻¹ • q,by
    simp only [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_of_nonneg hq₀.le,inv_mul_cancel₀ hq₀.ne']⟩
  let g := sphereHomeomorph.symm w
  have hg : quaternion g=‖q‖⁻¹ • q :=
    congrArg Subtype.val (sphereHomeomorph.apply_symm_apply w)
  refine ⟨g,?_⟩
  rw [pairing,hg,inner_smul_left,conj_trivial,real_inner_self_eq_norm_sq]
  field_simp

/-- Exact optimized log gain, on the rigid region-rotation sector. -/
def rotationGain (n : ℕ) (s : ℝ) (D : Set (Site 4 n)) (V : Field n)
    (X : Field (doubleIndex (doubleIndex n))) : ℝ :=
  let q := boundaryCenter n D V X+cutSize D • (1:ℍ)
  s*(‖q‖-pairing 1 q)

@[fun_prop] lemma continuous_rotationGain (n : ℕ) (s : ℝ) (D : Set (Site 4 n)) (V : Field n) :
    Continuous (rotationGain n s D V) := by
  unfold rotationGain
  fun_prop

theorem rotationGain_exact (n : ℕ) {s : ℝ} (hs : 0≤s) (D : Set (Site 4 n))
    (hD : ∀l : Link 4 n,l.1∈D→l.1+step l.2∉D) (V : Field n)
    (X : Field (doubleIndex (doubleIndex n))) :
    IsGreatest (Set.range (fun g : SU2=>Real.log (rotationKernel n s D V g X)-
      Real.log (rotationKernel n s D V 1 X))) (rotationGain n s D V X) := by
  let q := boundaryCenter n D V X+cutSize D • (1:ℍ)
  obtain ⟨g,hg⟩ := exists_pairing_norm q
  constructor
  · refine ⟨g,?_⟩
    change Real.log (rotationKernel n s D V g X)-Real.log (rotationKernel n s D V 1 X)=_
    rw [rotationKernel_log_ratio n s D hD V g X]
    change s*(pairing g q-pairing 1 q)=s*(‖q‖-pairing 1 q)
    rw [hg]
  · rintro _ ⟨h,rfl⟩
    change Real.log (rotationKernel n s D V h X)-Real.log (rotationKernel n s D V 1 X)≤_
    rw [rotationKernel_log_ratio n s D hD V h X]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right ((le_abs_self _).trans (abs_pairing_le h q)) _) hs

lemma rotationGain_le (n : ℕ) {s : ℝ} (hs : 0≤s) (D : Set (Site 4 n))
    (V : Field n) (X : Field (doubleIndex (doubleIndex n))) :
    rotationGain n s D V X≤(8/9:ℝ)*s*(‖boundaryCenter n D V X‖-pairing 1 (boundaryCenter n D V X)) := by
  unfold rotationGain
  exact (mul_le_mul_of_nonneg_left (addedPinning_alignment_le _ (cutSize_nonneg D)
    (boundaryCenter_norm_le n D V X)) hs).trans_eq (by ring)



/-- Gauge rotate the old field by the same element at the two levels of
lattice anchors. The older Wilson prior is unchanged by this map. -/
def rotateOld (n : ℕ) (D : Set (Site 4 n)) (g : SU2)
    (X : Field (doubleIndex (doubleIndex n))) : Field (doubleIndex (doubleIndex n)) :=
  WilsonDyadicGeometry.gaugeAct (regionGauge (liftedRegion (liftedRegion D)) g) X

private lemma rotatedCenter_transport (n : ℕ) (D : Set (Site 4 n)) (V : Field n)
    (g : SU2) (X : Field (doubleIndex (doubleIndex n))) :
    boundaryCenter n D V (rotateOld n D g X)=quaternion g*boundaryCenter n D V X := by
  unfold boundaryCenter
  rw [mul_sum]
  apply sum_congr rfl
  intro l _
  have hm : mean (rotateOld n D g X) l =
      quaternion (regionGauge (liftedRegion D) g l.1)*mean X l*
        quaternion (regionGauge (liftedRegion D) g (l.1+step l.2))⁻¹ := by
    rw [rotateOld,mean_gauge]
    simp only [regionGauge,liftedRegion,Set.mem_preimage,lowerSite_doubleSite]
  by_cases hl : l.1∈liftedRegion D <;> by_cases hr : l.1+step l.2∈liftedRegion D
  · simp [boundaryCenterRow,hl,hr]
  · simp [boundaryCenterRow,hl,hr,hm,regionGauge,quaternion_one,mul_assoc]
  · have hg : (star (quaternion g))⁻¹=quaternion g := by
      rw [←quaternion_inv_star,←quaternion_inv,inv_inv]
    simp [boundaryCenterRow,hl,hr,hm,regionGauge,quaternion_one,star_mul,hg,mul_assoc]
  · simp [boundaryCenterRow,hl,hr]

private lemma undo_lifted_rotation (n : ℕ) (D : Set (Site 4 n)) (V : Field n) (g : SU2) :
    WilsonDyadicGeometry.gaugeAct (regionGauge (liftedRegion D) g⁻¹) (rotatedReference n D V g)=
      referenceLift V := by
  rw [rotatedReference_eq_gauge]
  funext l
  by_cases hl : l.1∈liftedRegion D <;> by_cases hr : l.1+step l.2∈liftedRegion D <;>
    simp only [WilsonDyadicGeometry.gaugeAct,regionGauge,hl,hr,ite_true,ite_false,inv_one] <;> group

private lemma incoming_baseline_transport (n : ℕ) (s : ℝ) (D : Set (Site 4 n)) (V : Field n)
    (g : SU2) (X : Field (doubleIndex (doubleIndex n))) :
    density (doubleIndex n) s (referenceLift V,rotateOld n D g⁻¹ X) =
      density (doubleIndex n) s (rotatedReference n D V g,X) := by
  have h := density_gauge (doubleIndex n) s
    (regionGauge (liftedRegion (liftedRegion D)) g⁻¹) X (rotatedReference n D V g)
  have hrestrict : (fun x =>regionGauge (liftedRegion (liftedRegion D)) g⁻¹ (doubleSite x))=
      regionGauge (liftedRegion D) g⁻¹ := by
    funext x
    simp only [regionGauge,liftedRegion,Set.mem_preimage,lowerSite_doubleSite]
  rw [hrestrict,undo_lifted_rotation] at h
  exact h

@[fun_prop] private lemma continuous_rotationKernel_input (n : ℕ) (s : ℝ)
    (D : Set (Site 4 n)) (V : Field n) (g : SU2) :
    Continuous (rotationKernel n s D V g) := by
  unfold rotationKernel
  fun_prop

private lemma rotationKernel_baseline_transport (n : ℕ) (s : ℝ) (D : Set (Site 4 n))
    (hD : ∀l : Link 4 n,l.1∈D→l.1+step l.2∉D) (V : Field n)
    (g : SU2) (X : Field (doubleIndex (doubleIndex n))) :
    rotationKernel n s D V 1 (rotateOld n D g⁻¹ X)=
      rotationKernel n s D V 1 X*Real.exp (s*(pairing g (boundaryCenter n D V X)-
        pairing 1 (boundaryCenter n D V X))) := by
  have he := congrArg Real.exp (log_incoming_rotation n s D hD V g X)
  rw [Real.exp_sub,Real.exp_log (density_pos _ _ _),Real.exp_log (density_pos _ _ _)] at he
  have hi := (div_eq_iff (density_pos _ _ _).ne').mp he
  unfold rotationKernel
  rw [rotatedReference_one,incoming_baseline_transport,hi]
  ring

@[fun_prop] private lemma continuous_rotateOld (n : ℕ) (D : Set (Site 4 n)) :
    Continuous (fun p : Field (doubleIndex (doubleIndex n))×SU2=>rotateOld n D p.2⁻¹ p.1) := by
  apply continuous_pi
  intro l
  unfold rotateOld WilsonDyadicGeometry.gaugeAct regionGauge
  split_ifs <;> fun_prop

private lemma integral_orbit_average (n : ℕ) (D : Set (Site 4 n))
    {F : Field (doubleIndex (doubleIndex n))→ℝ} (hF : Continuous F) :
    (∫X : Field (doubleIndex (doubleIndex n)),∫g : SU2,F (rotateOld n D g⁻¹ X))=
      ∫X : Field (doubleIndex (doubleIndex n)),F X := by
  have hi : Integrable (fun p : Field (doubleIndex (doubleIndex n)) × SU2=>
      F (rotateOld n D p.2⁻¹ p.1)) (volume.prod volume) :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  rw [integral_integral_swap hi]
  have he (g : SU2) :
      (∫X : Field (doubleIndex (doubleIndex n)),F (rotateOld n D g⁻¹ X))=
        ∫X : Field (doubleIndex (doubleIndex n)),F X := by
    have hm := SU2WilsonAveragedGauge.measurePreserving_gaugeAct
      (regionGauge (liftedRegion (liftedRegion D)) g⁻¹)
    have h := integral_map_of_stronglyMeasurable (μ:=(volume : Measure (Field (doubleIndex (doubleIndex n)))))
      hm.measurable hF.stronglyMeasurable
    rw [hm.map_eq] at h
    exact h.symm
  simp_rw [he]
  simp

private lemma orbit_bound_aux (s a : ℝ) (hs : 0<s) (q : ℍ)
    (ha : 0≤a) :
    (∫g : SU2, a*Real.exp (s*(pairing g q-pairing 1 q))*
        Real.exp ((8/9:ℝ)*s*(‖q‖-pairing g q)))≤
      (9:ℝ)^8*∫g : SU2,a*Real.exp (s*(pairing g q-pairing 1 q)) := by
  have h := orbit_fractional s ‖q‖ (8/9) hs (by norm_num) (by norm_num) q
  simp only [sub_self,mul_zero,Real.exp_zero,mul_one] at h
  let k := a*Real.exp (s*(‖q‖-pairing 1 q))
  have h₀ (g : SU2) : a*Real.exp (s*(pairing g q-pairing 1 q))=
      k*Real.exp (-s*(‖q‖-pairing g q)) := by
    dsimp only [k]
    rw [mul_assoc,←Real.exp_add]
    congr 2
    ring
  have h₁ (g : SU2) :
      a*Real.exp (s*(pairing g q-pairing 1 q))*Real.exp ((8/9:ℝ)*s*(‖q‖-pairing g q))=
        k*Real.exp (-((1-(8/9:ℝ))*s)*(‖q‖-pairing g q)) := by
    rw [h₀,mul_assoc,←Real.exp_add]
    congr 2
    ring
  simp_rw [h₁]
  rw [integral_const_mul]
  have hR :
      (∫g : SU2,a*Real.exp (s*(pairing g q-pairing 1 q)))=
        k*∫g : SU2,Real.exp (-s*(‖q‖-pairing g q)) := by simp_rw [h₀,integral_const_mul]
  rw [hR,mul_left_comm]
  have hc : ((1-(8/9:ℝ))⁻¹)^8=(9:ℝ)^8 := by norm_num
  rw [hc] at h
  exact mul_le_mul_of_nonneg_left h (mul_nonneg ha (Real.exp_pos _).le)

/-- An actual full-Haar normalized comparison for the optimized coherent
rotation. The same prior (and any nonnegative invariant mark included in it)
occurs on both sides. Constants precede width, volume, retained field and
every earlier history length. -/
theorem integral_rotationGain_le (n : ℕ) {s : ℝ} (hs : 0<s) (D : Set (Site 4 n))
    (hD : ∀l : Link 4 n,l.1∈D→l.1+step l.2∉D) (V : Field n)
    (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hA : ∀X,0≤A X)
    (hAg : ∀g X,A (rotateOld n D g X)=A X) :
    (∫X : Field (doubleIndex (doubleIndex n)),A X*rotationKernel n s D V 1 X*
      Real.exp (rotationGain n s D V X))≤
        (9:ℝ)^8*∫X : Field (doubleIndex (doubleIndex n)),A X*rotationKernel n s D V 1 X := by
  let W (X : Field (doubleIndex (doubleIndex n))) := A X*rotationKernel n s D V 1 X
  let Q := boundaryCenter n D V
  let T (X : Field (doubleIndex (doubleIndex n))) :=
    W X*Real.exp ((8/9:ℝ)*s*(‖Q X‖-pairing 1 (Q X)))
  have hW : Continuous W := by unfold W;fun_prop
  have hT : Continuous T := by unfold T Q;fun_prop
  have hW₀ (X : Field (doubleIndex (doubleIndex n))) := mul_nonneg (hA X)
    (rotationKernel_pos n s D V 1 X).le
  have h₁ :
      (∫X,W X*Real.exp (rotationGain n s D V X))≤∫X,T X :=
    integral_mono (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ hT)
      (fun X=>mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (rotationGain_le n hs.le D V X)) (hW₀ X))
  change _≤(9:ℝ)^8*∫X,W X
  apply h₁.trans
  have hWT (X : Field (doubleIndex (doubleIndex n))) (g : SU2) :
      W (rotateOld n D g⁻¹ X)=W X*Real.exp (s*(pairing g (Q X)-pairing 1 (Q X))) := by
    dsimp only [W,Q]
    rw [hAg,rotationKernel_baseline_transport n s D hD V g X]
    ring
  have hqt (X : Field (doubleIndex (doubleIndex n))) (g : SU2) :
      ‖Q (rotateOld n D g⁻¹ X)‖=‖Q X‖ ∧
      pairing 1 (Q (rotateOld n D g⁻¹ X))=pairing g (Q X) := by
    dsimp only [Q]
    rw [rotatedCenter_transport]
    refine ⟨by simp only [norm_mul,norm_quaternion,one_mul],?_⟩
    rw [pairing_one_left,inv_inv]
  have hloc (X : Field (doubleIndex (doubleIndex n))) :
      (∫g : SU2,T (rotateOld n D g⁻¹ X))≤
        (9:ℝ)^8*∫g : SU2,W (rotateOld n D g⁻¹ X) := by
    dsimp only [T]
    simp_rw [hWT,fun g=>(hqt X g).1,fun g=>(hqt X g).2]
    exact orbit_bound_aux s (W X) hs (Q X) (hW₀ X)
  rw [←integral_orbit_average n D hT,←integral_orbit_average n D hW,←integral_const_mul]
  apply integral_mono _ _ hloc
  · exact (CompactTransferGap.IntegralKernel.integrable_continuous_fun
      (volume.prod volume) (hT.comp (continuous_rotateOld n D))).integral_prod_left
  · exact ((CompactTransferGap.IntegralKernel.integrable_continuous_fun
      (volume.prod volume) (hW.comp (continuous_rotateOld n D))).integral_prod_left).const_mul _



open SU2WilsonAveragedRooted (RootConfig RootIndex)
open SU2WilsonAveragedRegional (rootLink rootLink_injective)
open WilsonKernelConditionalCoercivity (twoKernel)
open WilsonRegionalMinimum (wilsonPrefix wilsonPrefix_pos)
open WilsonKineticWinding (integerEnergy integerEnergy_gauge)

/-- Relative rooted coordinates of the same reference lift after rotation.
They keep the origin and the exterior convention of the actual centered kernel. -/
def rotationRoots (n : ℕ) (D : Set (Site 4 n)) (V : Field n) (g : SU2) : RootConfig n :=
  let W := WilsonDyadicGeometry.gaugeAct (regionGauge D g) V
  fun i => match i with
    | Sum.inl l => W l*(V l)⁻¹
    | Sum.inr k => SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n W k*
        (SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n V k)⁻¹

theorem rootedSection_rotationRoots (n : ℕ) (D : Set (Site 4 n)) (V : Field n) (g : SU2) :
    rootedSection n V (rotationRoots n D V g)=rotatedReference n D V g := by
  let W := WilsonDyadicGeometry.gaugeAct (regionGauge D g) V
  have h₁ : (fun l : Link 4 n=>rotationRoots n D V g (.inl l))*V=W := by
    funext l
    simp only [rotationRoots,Pi.mul_apply,inv_mul_cancel_right,W]
  have h₂ : (fun l=>rotationRoots n D V g (.inr l))*
      SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n V=
        SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n W := by
    funext l
    simp only [rotationRoots,Pi.mul_apply,inv_mul_cancel_right,W]
  unfold rootedSection
  rw [h₁,h₂,SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField_referenceField]
  rfl

@[simp] lemma rotationRoots_one (n : ℕ) (D : Set (Site 4 n)) (V : Field n) :
    rotationRoots n D V 1=1 := by
  have he : WilsonDyadicGeometry.gaugeAct (regionGauge D 1) V=V := by
    rw [regionGauge_one]
    funext l
    simp [WilsonDyadicGeometry.gaugeAct]
  funext i
  cases i <;> simp [rotationRoots,he]

lemma rotationRoots_exterior (n : ℕ) (D : Set (Site 4 n))
    (hD : ∀l : Link 4 n,l.1∈D→l.1+step l.2∉D) (V : Field n) (g : SU2) (i : RootIndex n)
    (hi : ¬crosses (liftedRegion D) (rootLink n i)) : rotationRoots n D V g i=1 := by
  have he := WilsonRootNoiseBirth.noise_rootLink n V (rotationRoots n D V g) i
  rw [rootedSection_rotationRoots,WilsonRootNoiseBirth.noise] at he
  have hg : WilsonBlockGauge.gaugeFix (rotatedReference n D V g)=rotatedReference n D V g :=
    WilsonBlockGauge.gaugeFix_referenceLift _
  rw [hg] at he
  rw [←he]
  let l := rootLink n i
  rw [rotatedReference_eq_gauge]
  change WilsonDyadicGeometry.gaugeAct (regionGauge (liftedRegion D) g) (referenceLift V) l*
    (referenceLift V l)⁻¹=1
  have hside : l.1∈liftedRegion D ↔ l.1+step l.2∈liftedRegion D := not_not.mp hi
  by_cases hl : l.1∈liftedRegion D
  · have hr := hside.mp hl
    simp [WilsonDyadicGeometry.gaugeAct,regionGauge,hl,hr,reference_inside D hD V l hl hr]
  · have hr : l.1+step l.2∉liftedRegion D := fun hp=>hl (hside.mpr hp)
    simp [WilsonDyadicGeometry.gaugeAct,regionGauge,hl,hr]

theorem rotationKernel_eq_twoKernel (n : ℕ) (s : ℝ) (D : Set (Site 4 n)) (V : Field n)
    (g : SU2) (X : Field (doubleIndex (doubleIndex n))) :
    rotationKernel n s D V g X=twoKernel n s X V (rotationRoots n D V g) := by
  change _=density (doubleIndex n) s (rootedSection n V (rotationRoots n D V g),X)*
    density n s (V,rootedSection n V (rotationRoots n D V g))
  rw [rootedSection_rotationRoots]
  rfl

private lemma wilsonPrefix_gauge (n h : ℕ) (β : ℝ) (g : Site 4 (doubleIndex (doubleIndex n))→SU2)
    (X : Field (doubleIndex (doubleIndex n))) :
    wilsonPrefix n h β (WilsonDyadicGeometry.gaugeAct g X)=wilsonPrefix n h β X := by
  unfold wilsonPrefix
  apply SU2WilsonAveragedGauge.chain_density_gauge
  intro g' U
  let m := scaleIndex (doubleIndex (doubleIndex n)) h
  have he (T : Field m) :
      WilsonLocalResponse.realDensity (SU2BoundaryResponse.model m univ)
          (SU2BoundaryResponse.model_continuous m univ) β T=
        Real.exp (-β*SU2WilsonAssembly.ScaleTwo.totalAction m T) := by
    simp only [WilsonLocalResponse.realDensity,ContinuousMap.coe_mk,SU2BoundaryResponse.model,
      InhomogeneousWilsonCrossing.Model.masked,Finset.mem_univ,ite_true,StrongCouplingCrossing.potential,
      SU2BoundaryResponse.plaquetteEnergy]
    rw [←Real.exp_sum,SU2WilsonAssembly.ScaleTwo.totalAction_apply,mul_sum]
  rw [he,he,SU2WilsonAssembly.ScaleTwo.totalAction_gauge]

/-- Uniform price for the coherent rotation under the actual arbitrary-depth
Wilson prior. The full selected integer-path source is present in both
integrals, with its prescribed reference index. -/
theorem wilson_rotationGain_marked_le (n h j : ℕ) {β : ℝ} (hβ : 0<β)
    (x : Site 4 n) (V : Field n) (t : ℝ)
    (T : Finset (Plaquette 4 (doubleIndex (doubleIndex n)))) :
    let s := 4*β
    let W (X : Field (doubleIndex (doubleIndex n))) :=
      wilsonPrefix n h β X*Real.exp (t*β*integerEnergy j T X)*twoKernel n s X V 1
    (∫X,W X*Real.exp (rotationGain n s {x} V X))≤(9:ℝ)^8*∫X,W X := by
  let A : C(Field (doubleIndex (doubleIndex n)),ℝ) :=
    ⟨fun X=>wilsonPrefix n h β X*Real.exp (t*β*integerEnergy j T X),by fun_prop⟩
  have hAg (g : SU2) (X : Field (doubleIndex (doubleIndex n))) :
      A (rotateOld n {x} g X)=A X := by
    unfold A rotateOld
    simp only [ContinuousMap.coe_mk,wilsonPrefix_gauge]
    rw [integerEnergy_gauge]
  have hp := integral_rotationGain_le n (s:=4*β) (by positivity) {x}
    (noBoth_singleton x) V A (fun X=>mul_nonneg (wilsonPrefix_pos n h β X).le (Real.exp_pos _).le) hAg
  simp only [rotationKernel_eq_twoKernel,rotationRoots_one,A,ContinuousMap.coe_mk] at hp
  exact hp



open WilsonRegionalMinimum (currentWeight currentWeight_pos)

/-- On the coherent curve the actual older marginal is constant by gauge
covariance. The outgoing pinning response is therefore exact, including
every older Haar integration and every outgoing normalizer. -/
theorem currentWeight_rotation_log (n : ℕ) (s : ℝ) (D : Set (Site 4 n))
    (hD : ∀l : Link 4 n,l.1∈D→l.1+step l.2∉D) (V : Field n)
    (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hA : ∀X,0<A X)
    (hAg : ∀ (g : Site 4 (doubleIndex (doubleIndex n))→SU2) X,
      A (WilsonDyadicGeometry.gaugeAct g X)=A X) (g : SU2) :
    -Real.log (currentWeight n s A V (rotationRoots n D V g))+
      Real.log (currentWeight n s A V 1)=s*cutSize D*potential g := by
  have h := SU2WilsonAveragedGauge.coarseDensity_gauge (doubleIndex n) s A hAg
    (regionGauge (liftedRegion D) g) (referenceLift V)
  rw [←rotatedReference_eq_gauge] at h
  change -Real.log (coarseDensity (doubleIndex n) s A (rootedSection n V (rotationRoots n D V g))*
      density n s (V,rootedSection n V (rotationRoots n D V g)))+
    Real.log (coarseDensity (doubleIndex n) s A (rootedSection n V 1)*
      density n s (V,rootedSection n V 1))=_
  rw [rootedSection_rotationRoots,rootedSection_one,h]
  rw [Real.log_mul (coarseDensity_pos _ _ _ hA _).ne' (density_pos _ _ _).ne',
    Real.log_mul (coarseDensity_pos _ _ _ hA _).ne' (density_pos _ _ _).ne']
  rw [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,←pairing_one]
  linarith only [log_outgoing_rotation n s D hD V g]

private lemma cutSize_singleton {n : ℕ} (x : Site 4 n) :
    cutSize ({x}:Set (Site 4 n))=8 := by
  unfold cutSize
  rw [Fintype.sum_prod_type,sum_comm]
  have h (μ : Fin 4) (y : Site 4 n) :
      (if crosses ({x}:Set (Site 4 n)) (y,μ) then (1:ℝ) else 0) =
        (if y=x then (1:ℝ) else 0)+(if y=x-step μ then 1 else 0) := by
    have he : y+step μ=x ↔ y=x-step μ := eq_sub_iff_add_eq.symm
    have hdis : ¬(y=x ∧ y=x-step μ) := by
      rintro ⟨h₁,h₂⟩
      exact noBoth_singleton x (y,μ) h₁ (he.mpr h₂)
    have hcross : crosses ({x}:Set (Site 4 n)) (y,μ) ↔ y=x ∨ y=x-step μ := by
      change (¬ ((y=x) ↔ y+step μ=x)) ↔ _
      rw [he]
      tauto
    rw [hcross]
    by_cases h₁ : y=x <;> by_cases h₂ : y=x-step μ
    · exact (hdis ⟨h₁,h₂⟩).elim
    · have hl : x≠x-step μ := fun h=>h₂ (h₁.trans h)
      norm_num only [h₁,hl,true_or,ite_true,ite_false,add_zero]
    · have hr : x-step μ≠x := fun h=>h₁ (h₂.trans h)
      norm_num only [h₂,hr,or_true,ite_true,ite_false,zero_add]
    · norm_num only [h₁,h₂,or_false,ite_false,add_zero]
  simp_rw [h,sum_add_distrib,Finset.sum_ite_eq',mem_univ,ite_true]
  norm_num

private lemma potential_curve_eq (a : Vector) : (fun τ : ℝ=>potential (expChart (τ • a)))=fun τ=>1-Real.cos (τ*‖a‖) := by
  funext τ
  rw [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_expChart,norm_smul,Real.norm_eq_abs]
  by_cases hτ : 0≤τ
  · rw [abs_of_nonneg hτ]
  · rw [abs_of_neg (lt_of_not_ge hτ),neg_mul,Real.cos_neg]

private lemma potential_curve_second (a : Vector) :
    deriv (deriv (fun τ : ℝ=>potential (expChart (τ • a)))) 0=‖a‖^2 := by
  have hd (τ : ℝ) : HasDerivAt (fun r=>1-Real.cos (r*‖a‖))
      (Real.sin (τ*‖a‖)*‖a‖) τ := by
    simpa only [id_eq,one_mul,neg_mul,neg_neg] using
      (((hasDerivAt_id τ).mul_const ‖a‖).cos.const_sub (1:ℝ))
  have h₁ : deriv (fun τ : ℝ=>1-Real.cos (τ*‖a‖))=fun τ=>Real.sin (τ*‖a‖)*‖a‖ :=
    funext (fun τ=>(hd τ).deriv)
  have h₂ : HasDerivAt (fun τ : ℝ=>Real.sin (τ*‖a‖)*‖a‖) (‖a‖^2) 0 := by
    simpa only [id_eq,zero_mul,Real.cos_zero,one_mul,pow_two] using
      (((hasDerivAt_id (0:ℝ)).mul_const ‖a‖).sin.mul_const ‖a‖)
  rw [potential_curve_eq,h₁,h₂.deriv]

private lemma potential_scaled_second (a : Vector) (f : ℝ→ℝ) (c C : ℝ)
    (he : f=fun τ=>c*potential (expChart (τ • a))-C) :
    deriv (deriv f) 0=c*‖a‖^2 := by
  rw [he]
  have hC : ContDiff ℝ 2 (fun τ : ℝ=>potential (expChart (τ • a))) := by
    rw [potential_curve_eq]
    fun_prop
  have hp := hC.differentiable (by norm_num)
  have hpa := hC.differentiable_deriv_two
  have hder : deriv (fun τ : ℝ=>c*potential (expChart (τ • a))-C)=
      fun τ=>c*deriv (fun r : ℝ=>potential (expChart (r • a))) τ := by
    funext τ
    exact (((hp τ).hasDerivAt.const_mul c).sub_const C).deriv
  rw [hder,((hpa 0).hasDerivAt.const_mul c).deriv,potential_curve_second]



/-- Exact positive coherent curvature for the actual Wilson history,
with the nonrotating current roots fixed at their reference values. -/
theorem wilson_rotation_second (n h : ℕ) (β : ℝ) (x : Site 4 n)
    (V : Field n) (a : Vector) :
    deriv (deriv (fun τ : ℝ=>
      -Real.log (currentWeight n (4*β) (wilsonPrefix n h β) V
        (rotationRoots n {x} V (expChart (τ • a)))))) 0=32*β*‖a‖^2 := by
  let f := fun τ : ℝ=>-Real.log (currentWeight n (4*β) (wilsonPrefix n h β) V
    (rotationRoots n {x} V (expChart (τ • a))))
  let C := Real.log (currentWeight n (4*β) (wilsonPrefix n h β) V 1)
  have he : f=fun τ=>32*β*potential (expChart (τ • a))-C := by
    funext τ
    have h := currentWeight_rotation_log n (4*β) {x} (noBoth_singleton x) V
      (wilsonPrefix n h β) (wilsonPrefix_pos n h β) (wilsonPrefix_gauge n h β) (expChart (τ • a))
    rw [cutSize_singleton] at h
    dsimp only [f,C]
    linarith only [h]
  change deriv (deriv f) 0=_
  exact potential_scaled_second a f (32*β) C he

open SU2WilsonAveragedRegional (meanSupport mean_rootedSection_depends card_meanSupport_le)
open WilsonBlockGauge (IsTree)
open WilsonConditionalCenter (rootLink_eq_freeEdge)
open SU2WilsonAveragedFourier (freeEdge_surjective)

private lemma rootedSection_atRoot (n : ℕ) (V : Field n) (u : RootConfig n) (i : RootIndex n) :
    rootedSection n V u (rootLink n i)=u i*referenceLift V (rootLink n i) := by
  have h := WilsonRootNoiseBirth.noise_rootLink n V u i
  have hg : WilsonBlockGauge.gaugeFix (rootedSection n V u)=rootedSection n V u :=
    SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField n _ _
  rw [WilsonRootNoiseBirth.noise,hg] at h
  exact (mul_inv_eq_iff_eq_mul).mp h

private def rotateRootValue (n : ℕ) (D : Set (Site 4 n)) (V : Field n) (g : SU2)
    (i : RootIndex n) (u : SU2) : SU2 :=
  let e := rootLink n i
  let R := referenceLift V e
  let G := regionGauge (liftedRegion D) g
  (G e.1*u)*(R*(G (e.1+step e.2))⁻¹*R⁻¹)

private lemma rootedSection_rotateRootValue (n : ℕ) (D : Set (Site 4 n)) (V : Field n) (g : SU2)
    (u : RootConfig n) :
    rootedSection n V (fun i=>rotateRootValue n D V g i (u i)) =
      WilsonDyadicGeometry.gaugeAct (regionGauge (liftedRegion D) g) (rootedSection n V u) := by
  funext e
  by_cases he : IsTree e
  · have h (v : RootConfig n) : rootedSection n V v e=1 :=
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField_tree n _ _ e he
    rw [WilsonDyadicGeometry.gaugeAct,h,h]
    simp [regionGauge,liftedRegion,lowerSite_add_step,he.1]
  · obtain ⟨i,hi⟩:=freeEdge_surjective n e he
    rw [←rootLink_eq_freeEdge] at hi
    rw [←hi,WilsonDyadicGeometry.gaugeAct,rootedSection_atRoot,rootedSection_atRoot]
    dsimp only [rotateRootValue]
    group

private lemma rotateRootValue_one (n : ℕ) (D : Set (Site 4 n)) (V : Field n) (g : SU2)
    (i : RootIndex n) : rotateRootValue n D V g i 1=rotationRoots n D V g i := by
  have he := rootedSection_rotateRootValue n D V g 1
  rw [rootedSection_one,←rotatedReference_eq_gauge,←rootedSection_rotationRoots] at he
  have hp := congrArg (fun u=>WilsonRootNoiseBirth.noise V u (rootLink n i)) he
  rw [WilsonRootNoiseBirth.noise_rootLink,WilsonRootNoiseBirth.noise_rootLink] at hp
  exact hp

private lemma mean_liftedGauge (n : ℕ) (D : Set (Site 4 n)) (U : Field (doubleIndex n))
    (g : SU2) (l : Link 4 n) :
    mean (WilsonDyadicGeometry.gaugeAct (regionGauge (liftedRegion D) g) U) l=
      frame (regionGauge D g l.1) (regionGauge D g (l.1+step l.2)) (mean U l) := by
  rw [mean_gauge,frame_apply]
  simp only [regionGauge,liftedRegion,Set.mem_preimage,lowerSite_doubleSite]

private lemma log_outgoing_of_matched_cut (n : ℕ) (s : ℝ) (D : Set (Site 4 n))
    (hD : ∀l : Link 4 n,l.1∈D→l.1+step l.2∉D) (V : Field n) (g : SU2)
    (U : Field (doubleIndex n)) (hU : ∀l : Link 4 n,crosses D l→mean U l=quaternion (V l)) :
    Real.log (density n s (V,WilsonDyadicGeometry.gaugeAct (regionGauge (liftedRegion D) g) U))-
      Real.log (density n s (V,U))=s*(cutSize D*(pairing g (1:ℍ)-1)) := by
  rw [←log_outgoing_rotation n s D hD V g]
  simp only [log_density,←sum_sub_distrib,rotatedReference_eq_gauge,mean_liftedGauge]
  apply sum_congr rfl
  intro l _
  by_cases hl : crosses D l
  · rw [hU l hl,mean_referenceLift]
  · have hside : l.1∈D ↔ l.1+step l.2∈D := not_not.mp hl
    have ha : l.1∉D := fun ht=>hD l ht (hside.mp ht)
    have hb : l.1+step l.2∉D := fun ht=>ha (hside.mpr ht)
    simp only [regionGauge,ha,hb,ite_false,frame_apply,inv_one,quaternion_one,one_mul,mul_one,sub_self]

/-- Fill the selected coordinates, leaving the entire complementary group
configuration independent. -/
def fillRoots {n : ℕ} (S : Finset (RootIndex n)) (u : RootConfig n)
    (b : {i : RootIndex n // i∉S}→SU2) : RootConfig n :=
  fun i => if h : i∈S then u i else b ⟨i,h⟩

@[fun_prop] lemma continuous_fillRoots {n : ℕ} (S : Finset (RootIndex n)) (u : RootConfig n) :
    Continuous (fillRoots S u) := by
  apply continuous_pi
  intro i
  unfold fillRoots
  split_ifs <;> fun_prop

/-- The actual selected group density with the entire complementary current
Haar configuration integrated. A current gauge-invariant mark can be retained. -/
def selectedWeight (n : ℕ) (s : ℝ) (A : C(Field (doubleIndex (doubleIndex n)),ℝ))
    (V : Field n) (S : Finset (RootIndex n)) (M : C(Field (doubleIndex n),ℝ)) (u : RootConfig n) : ℝ :=
  ∫b : {i : RootIndex n // i∉S}→SU2,
    currentWeight n s A V (fillRoots S u b)*M (rootedSection n V (fillRoots S u b))

lemma selectedWeight_pos (n : ℕ) (s : ℝ) (A : C(Field (doubleIndex (doubleIndex n)),ℝ))
    (hA : ∀X,0<A X) (V : Field n) (S : Finset (RootIndex n))
    (M : C(Field (doubleIndex n),ℝ)) (hM : ∀X,0<M X) (u : RootConfig n) :
    0<selectedWeight n s A V S M u := by
  exact WilsonBlockElimination.partition_pos volume
    ⟨fun b=>currentWeight n s A V (fillRoots S u b)*M (rootedSection n V (fillRoots S u b)),by fun_prop⟩
    (fun b=>mul_pos (currentWeight_pos n s A hA V (fillRoots S u b)) (hM _))

/-- Exact coherent rotation of a selected marginal. The affected outgoing
means are among the selected coordinates. Every other current coordinate
and the complete older history are integrated with their original Haar law.
The marked and unmarked partitions have the same explicit response. -/
theorem selectedWeight_rotation (n : ℕ) (s : ℝ) (D : Set (Site 4 n))
    (hD : ∀l : Link 4 n,l.1∈D→l.1+step l.2∉D) (V : Field n)
    (S : Finset (RootIndex n)) (hS : ∀l : Link 4 n,crosses D l→meanSupport n l⊆S)
    (A : C(Field (doubleIndex (doubleIndex n)),ℝ))
    (hAg : ∀ (h : Site 4 (doubleIndex (doubleIndex n))→SU2) X,
      A (WilsonDyadicGeometry.gaugeAct h X)=A X)
    (M : C(Field (doubleIndex n),ℝ))
    (hMg : ∀ (h : Site 4 (doubleIndex n)→SU2) X,M (WilsonDyadicGeometry.gaugeAct h X)=M X)
    (g : SU2) :
    selectedWeight n s A V S M (rotationRoots n D V g)=
      Real.exp (-s*cutSize D*potential g)*selectedWeight n s A V S M 1 := by
  let B := {i : RootIndex n // i∉S}→SU2
  let rotate (b : B) : B := fun i=>rotateRootValue n D V g i.val (b i)
  have hm : MeasurePreserving rotate (volume : Measure B) volume := by
    apply measurePreserving_pi (fun _=>(volume : Measure SU2)) (fun _=>volume)
    intro i
    exact (measurePreserving_mul_right volume _).comp (measurePreserving_mul_left volume _)
  have hfill (b : B) :
      fillRoots S (rotationRoots n D V g) (rotate b)=
        fun i=>rotateRootValue n D V g i (fillRoots S 1 b i) := by
    funext i
    by_cases hi : i∈S
    · simp only [fillRoots,dite_eq_left hi,Pi.one_apply,rotateRootValue_one]
    · simp only [fillRoots,dite_eq_right hi,rotate]
  let F (b : B) := currentWeight n s A V (fillRoots S (rotationRoots n D V g) b)*
    M (rootedSection n V (fillRoots S (rotationRoots n D V g) b))
  have hF : Continuous F := by dsimp only [F];fun_prop
  have hIntegral := integral_map_of_stronglyMeasurable
    (μ:=(volume : Measure B)) hm.measurable hF.stronglyMeasurable
  rw [hm.map_eq] at hIntegral
  change (∫b : B,F b)=∫b : B,F (rotate b) at hIntegral
  change (∫b : B,F b) = _
  rw [hIntegral,selectedWeight,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with b
  dsimp only [F]
  rw [hfill,rootedSection_rotateRootValue,hMg]
  let G := regionGauge (liftedRegion D) g
  let U := rootedSection n V (fillRoots S 1 b)
  have hU (l : Link 4 n) (hl : crosses D l) : mean U l=quaternion (V l) := by
    rw [show U=rootedSection n V (fillRoots S 1 b) from rfl]
    have he := mean_rootedSection_depends n V l (fillRoots S 1 b) 1
      (fun i hi=>by simp only [fillRoots,dite_eq_left (hS l hl hi)])
    rw [he,rootedSection_one,mean_referenceLift]
  have hout := congrArg Real.exp (log_outgoing_of_matched_cut n s D hD V g U hU)
  rw [Real.exp_sub,Real.exp_log (density_pos _ _ _),Real.exp_log (density_pos _ _ _)] at hout
  have hou := (div_eq_iff (density_pos _ _ _).ne').mp hout
  have hp : s*(cutSize D*(pairing g (1:ℍ)-1))= -s*cutSize D*potential g := by
    rw [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,←pairing_one]
    ring
  rw [hp] at hou
  have hc := SU2WilsonAveragedGauge.coarseDensity_gauge (doubleIndex n) s A hAg G U
  change (coarseDensity (doubleIndex n) s A (rootedSection n V
      (fun i=>rotateRootValue n D V g i (fillRoots S 1 b i)))*
      density n s (V,rootedSection n V (fun i=>rotateRootValue n D V g i (fillRoots S 1 b i))))*M U=
      Real.exp (-s*cutSize D*potential g)*(coarseDensity (doubleIndex n) s A U*density n s (V,U)*M U)
  rw [rootedSection_rotateRootValue,hc,hou]
  ring



/-- The current curvature mark with all integer winding paths retained. -/
def windingInsertion {m : ℕ} (j : ℕ) (β t : ℝ) (T : Finset (Plaquette 4 m)) :
    C(Field m,ℝ) :=
  ⟨fun U=>Real.exp (t*β*integerEnergy j T U),by fun_prop⟩

private lemma windingInsertion_gauge {m : ℕ} (j : ℕ) (β t : ℝ) (T : Finset (Plaquette 4 m))
    (g : Site 4 m→SU2) (U : Field m) :
    windingInsertion j β t T (WilsonDyadicGeometry.gaugeAct g U)=windingInsertion j β t T U := by
  simp only [windingInsertion,ContinuousMap.coe_mk,integerEnergy_gauge]

private lemma windingInsertion_pos {m : ℕ} (j : ℕ) (β t : ℝ) (T : Finset (Plaquette 4 m))
    (U : Field m) : 0<windingInsertion j β t T U :=
  Real.exp_pos _

/-- A sufficient selected set for the one-cell rotation. It is the union of
the existing supports of the eight outgoing crossing means. -/
def rotationSupport (n : ℕ) (x : Site 4 n) : Finset (RootIndex n) :=
  (univ.filter (crosses ({x}:Set (Site 4 n)))).biUnion (meanSupport n)

theorem meanSupport_subset_rotationSupport (n : ℕ) (x : Site 4 n) (l : Link 4 n)
    (hl : crosses {x} l) : meanSupport n l⊆rotationSupport n x :=
  fun _ hi=>mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩,hi⟩

theorem card_rotationSupport_le (n : ℕ) (x : Site 4 n) : (rotationSupport n x).card≤256 := by
  let L := (univ : Finset (Link 4 n)).filter (crosses ({x}:Set (Site 4 n)))
  have he : (L.card : ℝ)=8 := by
    have h := cutSize_singleton x
    unfold cutSize at h
    rw [←Finset.sum_filter] at h
    simpa only [L,sum_const,nsmul_eq_mul,mul_one] using h
  have hL : L.card=8 := by exact_mod_cast he
  unfold rotationSupport
  exact (card_biUnion_le_card_mul L _ 32 (fun l _=>card_meanSupport_le n l)).trans_eq (by simp [hL])

/-- After both the older history and the entire current complement are
integrated, the selected coherent response is exactly the outgoing Wilson
potential. The complete current winding source is in both partitions. -/
theorem wilson_selected_rotation_log (n h j : ℕ) (β : ℝ) (x : Site 4 n) (V : Field n)
    (S : Finset (RootIndex n))
    (hS : ∀l : Link 4 n,crosses {x} l→meanSupport n l⊆S)
    (t : ℝ) (T : Finset (Plaquette 4 (doubleIndex n))) (g : SU2) :
    let Z (u : RootConfig n) :=
      selectedWeight n (4*β) (wilsonPrefix n h β) V S (windingInsertion j β t T) u
    (-Real.log (Z (rotationRoots n {x} V g))+Real.log (Z 1))=32*β*potential g := by
  dsimp only
  have he := selectedWeight_rotation n (4*β) {x} (noBoth_singleton x) V S hS
    (wilsonPrefix n h β) (wilsonPrefix_gauge n h β)
    (windingInsertion j β t T) (windingInsertion_gauge j β t T) g
  rw [he]
  rw [Real.log_mul (Real.exp_pos _).ne'
    (selectedWeight_pos n (4*β) (wilsonPrefix n h β) (wilsonPrefix_pos n h β)
      V S (windingInsertion j β t T) (windingInsertion_pos j β t T) 1).ne',
    Real.log_exp,cutSize_singleton]
  ring

/-- The sourced versus unsourced logarithmic partition ratio is exactly
constant on the selected coherent rotation of the actual Wilson measure. -/
theorem wilson_selected_source_logRatio (n h j : ℕ) (β : ℝ) (x : Site 4 n) (V : Field n)
    (S : Finset (RootIndex n))
    (hS : ∀l : Link 4 n,crosses {x} l→meanSupport n l⊆S)
    (t : ℝ) (T : Finset (Plaquette 4 (doubleIndex n))) (g : SU2) :
    let Z (a : ℝ) (u : RootConfig n) :=
      selectedWeight n (4*β) (wilsonPrefix n h β) V S (windingInsertion j β a T) u
    (Real.log (Z t (rotationRoots n {x} V g))-Real.log (Z 0 (rotationRoots n {x} V g)))=
      Real.log (Z t 1)-Real.log (Z 0 1) := by
  dsimp only
  linarith only [wilson_selected_rotation_log n h j β x V S hS t T g,
    wilson_selected_rotation_log n h j β x V S hS 0 T g]

/-- Exact selected coherent curvature of the full actual Wilson group
density. The cut-support condition leaves all other root variables
integrated, and the old integration depth is arbitrary. -/
theorem wilson_selected_rotation_second (n h j : ℕ) (β : ℝ) (x : Site 4 n) (V : Field n)
    (S : Finset (RootIndex n))
    (hS : ∀l : Link 4 n,crosses {x} l→meanSupport n l⊆S)
    (t : ℝ) (T : Finset (Plaquette 4 (doubleIndex n))) (a : Vector) :
    deriv (deriv (fun τ : ℝ=>
      -Real.log (selectedWeight n (4*β) (wilsonPrefix n h β) V S
        (windingInsertion j β t T) (rotationRoots n {x} V (expChart (τ • a)))))) 0=
      32*β*‖a‖^2 := by
  let Z (g : RootConfig n) :=
    selectedWeight n (4*β) (wilsonPrefix n h β) V S (windingInsertion j β t T) g
  let f := fun τ : ℝ=>-Real.log (Z (rotationRoots n {x} V (expChart (τ • a))))
  let C := Real.log (Z 1)
  have he : f=fun τ=>32*β*potential (expChart (τ • a))-C := by
    funext τ
    have h := wilson_selected_rotation_log n h j β x V S hS t T (expChart (τ • a))
    dsimp only [f,C,Z]
    linarith only [h]
  change deriv (deriv f) 0=_
  exact potential_scaled_second a f (32*β) C he



open SU2WilsonAveragedHaarFrames (adjointEquiv expChart_adjointEquiv)

/-- Coherent tangent in the original relative root frames. The incoming
side uses the transported inverse because the link orientation is reversed. -/
def rotationTangent (n : ℕ) (D : Set (Site 4 n)) (V : Field n) (a : Vector)
    (i : RootIndex n) : Vector :=
  let e := rootLink n i
  if e.1∈liftedRegion D then
    if e.1+step e.2∈liftedRegion D then 0 else a
  else if e.1+step e.2∈liftedRegion D then adjointEquiv (referenceLift V e) (-a) else 0

private lemma expChart_neg (a : Vector) : expChart (-a)=(expChart a)⁻¹ := by
  apply quaternion_injective
  simp only [quaternion_expChart,map_neg,quaternion_inv]
  let _ : NormedAlgebra ℚ ℍ := NormedAlgebra.restrictScalars ℚ ℝ ℍ
  exact NormedSpace.exp_neg _

/-- The exact group curve is a linear ray in the selected logarithmic
coordinates, with all frames and the orientation of each root retained. -/
theorem rotationRoots_expChart (n : ℕ) (D : Set (Site 4 n))
    (hD : ∀l : Link 4 n,l.1∈D→l.1+step l.2∉D) (V : Field n) (a : Vector)
    (τ : ℝ) (i : RootIndex n) :
    rotationRoots n D V (expChart (τ • a)) i=expChart (τ • rotationTangent n D V a i) := by
  rw [←rotateRootValue_one]
  let e := rootLink n i
  change (regionGauge (liftedRegion D) (expChart (τ • a)) e.1*1)*
    (referenceLift V e*(regionGauge (liftedRegion D) (expChart (τ • a)) (e.1+step e.2))⁻¹*
      (referenceLift V e)⁻¹)=_
  by_cases hl : e.1∈liftedRegion D <;> by_cases hr : e.1+step e.2∈liftedRegion D
  · simp [regionGauge,rotationTangent,←show e=rootLink n i from rfl,hl,hr,
      reference_inside D hD V e hl hr]
  · simp [regionGauge,rotationTangent,←show e=rootLink n i from rfl,hl,hr]
  · simp only [regionGauge,rotationTangent,←show e=rootLink n i from rfl,hl,hr,ite_false,
      ite_true,one_mul]
    rw [←map_smul,smul_neg,expChart_adjointEquiv,expChart_neg]
  · simp [regionGauge,rotationTangent,←show e=rootLink n i from rfl,hl,hr]

private lemma deriv_deriv_add_at_zero {f g : ℝ→ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) :
    deriv (deriv (fun τ=>f τ+g τ)) 0=deriv (deriv f) 0+deriv (deriv g) 0 := by
  have he : deriv (fun τ=>f τ+g τ)=ᶠ[𝓝 (0:ℝ)] fun τ=>deriv f τ+deriv g τ := by
    filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with t ht ht'
    exact deriv_add (ht.differentiableAt (by norm_num)) (ht'.differentiableAt (by norm_num))
  rw [he.deriv_eq]
  exact deriv_add
    ((hf.derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num))
    ((hg.derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num))

/-- The coherent curvature for the exact selected logarithmic law includes
the Haar contact on the true selected tangent. -/
theorem wilson_selected_rotation_coordinate_second (n h j : ℕ) (β : ℝ) (x : Site 4 n) (V : Field n)
    (S : Finset (RootIndex n)) (hS : ∀l : Link 4 n,crosses {x} l→meanSupport n l⊆S)
    (t : ℝ) (T : Finset (Plaquette 4 (doubleIndex n))) (a : Vector) :
    let Z (u : RootConfig n) :=
      selectedWeight n (4*β) (wilsonPrefix n h β) V S (windingInsertion j β t T) u
    let b (i : RootIndex n) := rotationTangent n {x} V a i
    deriv (deriv (fun τ : ℝ=>-Real.log (Z (fun i=>expChart (τ • b i)))+
      ∑i : S,haarPotential (τ • b i))) 0=
      32*β*‖a‖^2+(2/3:ℝ)*∑i : S,‖b i‖^2 := by
  let Z (u : RootConfig n) :=
    selectedWeight n (4*β) (wilsonPrefix n h β) V S (windingInsertion j β t T) u
  let f (τ : ℝ) := -Real.log (Z (rotationRoots n {x} V (expChart (τ • a))))
  let b := rotationTangent n {x} V a
  let J (τ : ℝ) := ∑i : S,haarPotential (τ • b i)
  have hcurve (τ : ℝ) : (fun i=>expChart (τ • b i))=rotationRoots n {x} V (expChart (τ • a)) :=
    funext (fun i=>(rotationRoots_expChart n {x} (noBoth_singleton x) V a τ i).symm)
  have hf : ContDiffAt ℝ 2 f 0 := by
    have he : f=fun τ=>32*β*potential (expChart (τ • a))-Real.log (Z 1) := by
      funext τ
      have h := wilson_selected_rotation_log n h j β x V S hS t T (expChart (τ • a))
      dsimp only [f,Z]
      linarith only [h]
    rw [he]
    have hp : ContDiff ℝ 2 (fun τ : ℝ=>potential (expChart (τ • a))) := by
      rw [potential_curve_eq]
      fun_prop
    exact (((contDiff_const : ContDiff ℝ 2 (fun _ : ℝ=>32*β)).mul hp).sub contDiff_const).contDiffAt
  have hJ : ContDiffAt ℝ 2 J 0 := by
    unfold J
    exact ContDiffAt.sum (fun i _=>WilsonCurrentWard.contDiffAt_haarPotential_line (b i))
  change deriv (deriv (fun τ : ℝ=>-Real.log (Z (fun i=>expChart (τ • b i)))+J τ)) 0=_
  simp_rw [hcurve]
  change deriv (deriv (fun τ=>f τ+J τ)) 0=_
  rw [deriv_deriv_add_at_zero hf hJ]
  congr 1
  · exact wilson_selected_rotation_second n h j β x V S hS t T a
  · exact WilsonCurrentWard.selectedHaar_ray_second (fun i : S=>b i)


/-- Exact logarithmic density on the coherent ray within the Haar chart.
The Jacobian is for the original selected coordinates. -/
theorem selected_rotation_logJacobian (n : ℕ) (s : ℝ) (D : Set (Site 4 n)) (V : Field n)
    (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hA : ∀X,0<A X)
    (S : Finset (RootIndex n)) (M : C(Field (doubleIndex n),ℝ)) (hM : ∀U,0<M U)
    (a : Vector) (τ : ℝ)
    (hτ : ∀i : S,‖τ • rotationTangent n D V a i‖<Real.pi) :
    let b (i : S) := τ • rotationTangent n D V a i
    let W := selectedWeight n s A V S M (rotationRoots n D V (expChart (τ • a)))
    (-Real.log (W*productJacobian b))=-Real.log W+∑i,haarPotential (b i) := by
  let b (i : S) := τ • rotationTangent n D V a i
  have hd : b∈logDomain S := by simpa [b,logDomain,Metric.mem_ball,dist_zero_right] using hτ
  dsimp only
  rw [Real.log_mul (selectedWeight_pos n s A hA V S M hM _).ne'
    (productJacobian_pos hd).ne',log_productJacobian hd]
  simp only [haarPotential,sum_neg_distrib]
  ring


private lemma rotationTangent_sq (n : ℕ) (D : Set (Site 4 n)) (V : Field n) (a : Vector)
    (i : RootIndex n) :
    ‖rotationTangent n D V a i‖^2=
      (if crosses (liftedRegion D) (rootLink n i) then ‖a‖^2 else 0) := by
  let e := rootLink n i
  by_cases hl : e.1∈liftedRegion D <;> by_cases hr : e.1+step e.2∈liftedRegion D <;>
    simp [rotationTangent,crosses,←show e=rootLink n i from rfl,hl,hr]

/-- The actual selected logarithmic direction pays at most sixty-four
copies of the direction of the one-cell rotation. -/
theorem rotationTangent_mass_le (n : ℕ) (x : Site 4 n) (V : Field n) (a : Vector)
    (S : Finset (RootIndex n)) :
    (∑i : S,‖rotationTangent n {x} V a i‖^2)≤64*‖a‖^2 := by
  let f (l : Link 4 (doubleIndex n)) : ℝ :=
    if crosses (liftedRegion ({x}:Set (Site 4 n))) l then ‖a‖^2 else 0
  have hf (l : Link 4 (doubleIndex n)) : 0≤f l := by
    unfold f
    split_ifs <;> positivity
  simp_rw [rotationTangent_sq]
  change (∑i∈S.attach,f (rootLink n i.val))≤_
  rw [sum_attach S (fun i : RootIndex n=>f (rootLink n i))]
  calc
    _=∑l∈S.image (rootLink n),f l := (sum_image (fun i _ j _ h=>rootLink_injective n h)).symm
    _≤∑l : Link 4 (doubleIndex n),f l :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun l _ _=>hf l)
    _=cutSize (liftedRegion ({x}:Set (Site 4 n)))*‖a‖^2 := by
      unfold cutSize
      rw [sum_mul]
      apply sum_congr rfl
      intro l _
      unfold f
      split_ifs <;> simp
    _=_ := by rw [cutSize_lifted,cutSize_singleton];norm_num

/-- A quantitative lower bound for the selected logarithmic reserve in
the coherent direction, expressed in the actual selected link mass. -/
theorem wilson_selected_rotation_coordinate_reserve (n h j : ℕ) {β : ℝ} (hβ : 0≤β)
    (x : Site 4 n) (V : Field n) (S : Finset (RootIndex n))
    (hS : ∀l : Link 4 n,crosses {x} l→meanSupport n l⊆S)
    (t : ℝ) (T : Finset (Plaquette 4 (doubleIndex n))) (a : Vector) :
    let Z (u : RootConfig n) :=
      selectedWeight n (4*β) (wilsonPrefix n h β) V S (windingInsertion j β t T) u
    let b (i : RootIndex n) := rotationTangent n {x} V a i
    (β/2+2/3)*(∑i : S,‖b i‖^2)≤
      deriv (deriv (fun τ : ℝ=>-Real.log (Z (fun i=>expChart (τ • b i)))+
        ∑i : S,haarPotential (τ • b i))) 0 := by
  dsimp only
  rw [wilson_selected_rotation_coordinate_second n h j β x V S hS t T a]
  have hh := mul_le_mul_of_nonneg_left (rotationTangent_mass_le n x V a S)
    (div_nonneg hβ (by norm_num : (0:ℝ)≤2))
  linarith only [hh]


end Mettapedia.QuantumTheory.YangMills.WilsonKernelGaugeOrbit
