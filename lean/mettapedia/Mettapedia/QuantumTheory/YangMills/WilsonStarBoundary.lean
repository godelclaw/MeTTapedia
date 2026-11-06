/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonStarSource

/-!
# Boundary-forced Wilson defects and their normalization

Use the fixed polynomial cutoff on squared plaquette chords: it is good
below theta/2 and bad above theta. Two staples separated by at least
4theta/3 force the union of their bad cutoffs to be at least1/20 for
EVERY value of the integrated link. Integration over the actual normalized
Wilson-star Haar law preserves this lower bound, at every real beta.

For every0<theta<=1 an explicit six-staple family has all staples within
theta of the identity and this separation. The same family works at every
nonnegative beta. Its normalized bad mass is at least1/20, whereas its
flat-reference mass is at most exp(8-2 beta theta^2/9). The classical
frustration cost, and the exact partition factor relating the two
normalizations, are retained. Small regular data do not by themselves
make a normalized conditional bad insertion rare.

These are exact compact SU(2) Haar statements for a Wilson star. A literal
periodic-lattice realization is checked separately in the diagnostic;
it is not formalized here. The result tests a local normalization shortcut.
It does not rule out a regional expansion that explicitly pays boundary
frustration, its interfaces and the corresponding sector reference ratios.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open MeasureTheory Finset
open scoped Classical Quaternion Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonStarBoundary
open Mettapedia.QuantumTheory.YangMills
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open WilsonStarActivity WilsonStarSource
open Mettapedia.Analysis.PolynomialCutoff

/-- The squared-chord cutoff with transition from theta/2 to theta. -/
def badChord (θ c : ℝ) : ℝ := 1-cutoff ((4*c^2-θ^2)/(3*θ^2))
lemma badChord_bounds (θ c : ℝ) : 0≤badChord θ c ∧ badChord θ c≤1 := by
  have h:=cutoff_bounds ((4*c^2-θ^2)/(3*θ^2))
  constructor <;> dsimp only [badChord] <;> linarith only [h.1,h.2]

lemma badChord_lower {θ c : ℝ} (hθ : 0<θ) (hc : 2*θ/3≤c) :
    (1/20:ℝ)≤badChord θ c := by
  have hθ2 : 0<θ^2 := sq_pos_of_pos hθ
  have hc0 : 0≤c := (by positivity : (0:ℝ)≤2*θ/3).trans hc
  have hs := (sq_le_sq₀ (by positivity : (0:ℝ)≤2*θ/3) hc0).mpr hc
  have hx : (7/27:ℝ)≤(4*c^2-θ^2)/(3*θ^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hs]
  have hp := antitone_cutoff hx
  have hnum : cutoff (7/27:ℝ)≤19/20 := by
    rw [cutoff_of_mem_Icc (by constructor <;> norm_num)]
    norm_num [transition]
  unfold badChord
  linarith only [hp,hnum]

/-- Staple distance is the actual Wilson plaquette chord. -/
lemma chord_eq (q v : SU2) :
    ‖quaternion q-quaternion v‖=‖quaternion (q*v⁻¹)-1‖ := by
  have h : (quaternion q-quaternion v)*quaternion (v⁻¹)=quaternion (q*v⁻¹)-1 := by
    rw [sub_mul,←quaternion_mul,←quaternion_mul,mul_inv_cancel,quaternion_one]
  have hn := congrArg norm h
  simpa only [norm_mul,norm_quaternion,mul_one] using hn

/-- The exact union weight of two complementary plaquette cutoffs. -/
def badPair (θ : ℝ) (q r v : SU2) : ℝ :=
  1-(1-badChord θ ‖quaternion q-quaternion v‖)*
    (1-badChord θ ‖quaternion r-quaternion v‖)

lemma badPair_bounds (θ : ℝ) (q r v : SU2) : 0≤badPair θ q r v ∧ badPair θ q r v≤1 := by
  have hq:=badChord_bounds θ ‖quaternion q-quaternion v‖
  have hr:=badChord_bounds θ ‖quaternion r-quaternion v‖
  have hprod : 0≤(1-badChord θ ‖quaternion q-quaternion v‖)*
      (1-badChord θ ‖quaternion r-quaternion v‖) := mul_nonneg (by linarith only [hq.2]) (by linarith only [hr.2])
  constructor <;> unfold badPair <;> nlinarith only [hq.1,hq.2,hr.1,hr.2,hprod,
    mul_nonneg hq.1 (show 0≤1-badChord θ ‖quaternion r-quaternion v‖ by linarith only [hr.2])]

/-- Frustrated staples force a defect independently of the integrated link. -/
lemma badPair_lower {θ : ℝ} (hθ : 0<θ) (q r : SU2)
    (hqr : 4*θ/3≤‖quaternion q-quaternion r‖) (v : SU2) :
    (1/20:ℝ)≤badPair θ q r v := by
  have hdist : ‖quaternion q-quaternion r‖≤
      ‖quaternion q-quaternion v‖+‖quaternion r-quaternion v‖ := by
    simpa only [sub_add_sub_cancel,norm_sub_rev (quaternion v) (quaternion r)] using
      norm_add_le (quaternion q-quaternion v) (quaternion v-quaternion r)
  have hq:=badChord_bounds θ ‖quaternion q-quaternion v‖
  have hr:=badChord_bounds θ ‖quaternion r-quaternion v‖
  by_cases h : 2*θ/3≤‖quaternion q-quaternion v‖
  · have hl:=badChord_lower hθ h
    have hm := mul_nonneg (show 0≤1-badChord θ ‖quaternion q-quaternion v‖ by linarith only [hq.2]) hr.1
    unfold badPair
    nlinarith only [hl,hm]
  · have h' : 2*θ/3≤‖quaternion r-quaternion v‖ := by linarith only [hqr,hdist,lt_of_not_ge h]
    have hl:=badChord_lower hθ h'
    have hm := mul_nonneg hq.1 (show 0≤1-badChord θ ‖quaternion r-quaternion v‖ by linarith only [hr.2])
    unfold badPair
    nlinarith only [hl,hm]

@[fun_prop] lemma continuous_badPair (θ : ℝ) (q r : SU2) : Continuous (badPair θ q r) := by
  unfold badPair badChord
  have hc : Continuous cutoff := continuous_jet 0 (by omega)
  fun_prop

variable {ι : Type*} [Fintype ι]

/-- The denominator is the actual boundary-dependent Wilson partition. -/
theorem conditional_badPair_lower {θ : ℝ} (hθ : 0<θ) (q r : SU2)
    (hqr : 4*θ/3≤‖quaternion q-quaternion r‖) (β : ℝ) (staples : ι→SU2) :
    (1/20:ℝ)≤(∫v : SU2,badPair θ q r v*Real.exp (-β*energy staples v))/
      partition β staples (fun _=>0) 0 := by
  have hz:=partition_pos β staples (fun _=>0) 0
  apply (le_div_iff₀ hz).mpr
  simp only [partition,tiltedEnergy,zero_mul,sub_zero]
  rw [←integral_const_mul]
  apply integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))
  intro v
  exact mul_le_mul_of_nonneg_right (badPair_lower hθ q r hqr v) (Real.exp_pos _).le

/-- The explicit unit quaternions have imaginary coordinates plus/minus3theta/4. -/
theorem exists_regular_forcing_pair {θ : ℝ} (hθ : 0<θ) (hθ1 : θ≤1) :
    ∃q r : SU2,‖quaternion q-1‖≤θ ∧ ‖quaternion r-1‖≤θ ∧
      4*θ/3≤‖quaternion q-quaternion r‖ := by
  let a := Real.sqrt (1-(3*θ/4)^2)
  let q0 : ℍ := ⟨a,3*θ/4,0,0⟩
  let r0 : ℍ := ⟨a,-(3*θ/4),0,0⟩
  have ht : θ^2≤1 := by nlinarith only [sq_nonneg (θ-1),mul_nonneg hθ.le (sub_nonneg.mpr hθ1)]
  have ha0 : 0≤a := Real.sqrt_nonneg _
  have ha : a^2=1-(3*θ/4)^2 := Real.sq_sqrt (by nlinarith only [ht])
  have hq : ‖q0‖=1 := by
    have hh := Quaternion.normSq_eq_norm_mul_self q0
    rw [Quaternion.normSq_def'] at hh
    change a^2+(3*θ/4)^2+0^2+0^2=‖q0‖*‖q0‖ at hh
    nlinarith only [ha,hh,norm_nonneg q0]
  have hr : ‖r0‖=1 := by
    have hh := Quaternion.normSq_eq_norm_mul_self r0
    rw [Quaternion.normSq_def'] at hh
    change a^2+(-(3*θ/4))^2+0^2+0^2=‖r0‖*‖r0‖ at hh
    nlinarith only [ha,hh,norm_nonneg r0]
  let q : SU2 := sphereHomeomorph.symm ⟨q0,by simpa only [Metric.mem_sphere,dist_zero_right] using hq⟩
  let r : SU2 := sphereHomeomorph.symm ⟨r0,by simpa only [Metric.mem_sphere,dist_zero_right] using hr⟩
  have hqq : quaternion q=q0 := congrArg Subtype.val (sphereHomeomorph.apply_symm_apply _)
  have hrr : quaternion r=r0 := congrArg Subtype.val (sphereHomeomorph.apply_symm_apply _)
  have hal : 1-θ^2/2≤a := by
    apply (sq_le_sq₀ (by nlinarith only [ht]) ha0).mp
    nlinarith only [ha,mul_nonneg (sq_nonneg θ) (sub_nonneg.mpr ht),sq_nonneg θ]
  refine ⟨q,r,?_,?_,?_⟩
  · rw [hqq]
    have hh := Quaternion.normSq_eq_norm_mul_self (q0-1)
    rw [Quaternion.normSq_def'] at hh
    simp only [Quaternion.re_sub,Quaternion.imI_sub,Quaternion.imJ_sub,Quaternion.imK_sub] at hh
    norm_num only [q0,Quaternion.re_one,Quaternion.imI_one,Quaternion.imJ_one,Quaternion.imK_one,sub_zero,zero_pow (by norm_num : (2:ℕ)≠0),add_zero] at hh
    nlinarith only [ha,hh,hal,norm_nonneg (q0-1),hθ]
  · rw [hrr]
    have hh := Quaternion.normSq_eq_norm_mul_self (r0-1)
    rw [Quaternion.normSq_def'] at hh
    simp only [Quaternion.re_sub,Quaternion.imI_sub,Quaternion.imJ_sub,Quaternion.imK_sub] at hh
    norm_num only [r0,Quaternion.re_one,Quaternion.imI_one,Quaternion.imJ_one,Quaternion.imK_one,sub_zero,zero_pow (by norm_num : (2:ℕ)≠0),add_zero] at hh
    nlinarith only [ha,hh,hal,norm_nonneg (r0-1),hθ]
  · rw [hqq,hrr]
    have hh := Quaternion.normSq_eq_norm_mul_self (q0-r0)
    rw [Quaternion.normSq_def'] at hh
    simp only [Quaternion.re_sub,Quaternion.imI_sub,Quaternion.imJ_sub,Quaternion.imK_sub] at hh
    norm_num only [q0,r0,sub_self,zero_pow (by norm_num : (2:ℕ)≠0),zero_add,add_zero] at hh
    have he : ‖q0-r0‖=3*θ/2 := by nlinarith only [hh,norm_nonneg (q0-r0),hθ]
    rw [he]
    linarith only [hθ]

theorem exists_regular_star_bad_mass {θ : ℝ} (hθ : 0<θ) (hθ1 : θ≤1) (β : ℝ) :
    ∃q : Fin 6→SU2,(∀i,‖quaternion (q i)-1‖≤θ) ∧
      4*θ/3≤‖quaternion (q 0)-quaternion (q 1)‖ ∧
      (1/20:ℝ)≤(∫v : SU2,badPair θ (q 0) (q 1) v*Real.exp (-β*energy q v))/
        partition β q (fun _=>0) 0 := by
  obtain ⟨q,r,hq,hr,hqr⟩:=exists_regular_forcing_pair hθ hθ1
  let s : Fin 6→SU2 := ![q,r,1,1,1,1]
  refine ⟨s,?_,hqr,conditional_badPair_lower hθ q r hqr β s⟩
  intro i
  fin_cases i <;> simp [s,hq,hr,hθ.le]

lemma stapleChord_sq (q v : SU2) :
    ‖quaternion q-quaternion v‖^2=2*(1-pairing q (quaternion v)) := by
  rw [norm_sub_sq_real,norm_quaternion,norm_quaternion]
  unfold pairing
  ring

theorem energy_pair_lower (q : ι→SU2) {i j : ι} (hij : i≠j) (v : SU2) :
    ‖quaternion (q i)-quaternion (q j)‖^2/4≤energy q v := by
  classical
  have hs : (1-pairing (q i) (quaternion v))+(1-pairing (q j) (quaternion v))≤energy q v := by
    have h := sum_le_sum_of_subset_of_nonneg (show ({i,j}:Finset ι)⊆univ from subset_univ _)
      (f:=fun k=>1-pairing (q k) (quaternion v)) (by
        intro k _ _
        have hp:=(abs_le.mp (abs_pairing_le (q k) (quaternion v))).2
        rw [norm_quaternion] at hp
        linarith only [hp])
    simpa only [Finset.sum_pair hij,energy] using h
  have hd : ‖quaternion (q i)-quaternion (q j)‖≤
      ‖quaternion (q i)-quaternion v‖+‖quaternion (q j)-quaternion v‖ := by
    simpa only [sub_add_sub_cancel,norm_sub_rev (quaternion v) (quaternion (q j))] using
      norm_add_le (quaternion (q i)-quaternion v) (quaternion v-quaternion (q j))
  have hn := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hd
  have ht := sq_nonneg (‖quaternion (q i)-quaternion v‖-‖quaternion (q j)-quaternion v‖)
  have hi:=stapleChord_sq (q i) v
  have hj:=stapleChord_sq (q j) v
  nlinarith only [hn,ht,hi,hj,hs]

/-- The true minimum supplies a suppression factor relative to the flat star. -/
theorem partition_minimum_bound [Nonempty ι] {β : ℝ} (hβ : 0≤β) (q : ι→SU2) :
    partition β q (fun _=>0) 0/flatPartition (Fintype.card ι) β≤
      Real.exp (8-β*minimumValue q (fun _=>0) 0/2) := by
  let m := minimumValue q (fun _=>0) 0
  have hE (v : SU2) : m≤energy q v := by
    simpa only [tiltedEnergy,zero_mul,sub_zero,m] using minimumValue_le q (fun _=>0) 0 v
  have hp (v : SU2) : Real.exp (-β*energy q v)≤
      Real.exp (-β*m/2)*Real.exp (-(β/2)*energy q v) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg hβ (sub_nonneg.mpr (hE v))]
  have hi:=integral_mono (μ:=(volume:Measure SU2))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)) hp
  rw [integral_const_mul] at hi
  have he : partition β q (fun _=>0) 0≤Real.exp (-β*m/2)*flatPartition (Fintype.card ι) (β/2) := by
    simpa only [partition,tiltedEnergy,zero_mul,sub_zero] using
      hi.trans (mul_le_mul_of_nonneg_left (partition_le_flat (β/2) q) (Real.exp_pos _).le)
  have hr : flatPartition (Fintype.card ι) (β/2)/flatPartition (Fintype.card ι) β≤Real.exp 8 := by
    simpa only [show (1-(1/2:ℝ))*β=β/2 by ring,show (16:ℝ)*(1/2)=8 by norm_num] using
      flat_ratio hβ (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1/2) (Fintype.card ι)
  calc
    _≤(Real.exp (-β*m/2)*flatPartition (Fintype.card ι) (β/2))/flatPartition (Fintype.card ι) β :=
      div_le_div_of_nonneg_right he (flatPartition_pos _ _).le
    _=Real.exp (-β*m/2)*(flatPartition (Fintype.card ι) (β/2)/flatPartition (Fintype.card ι) β) := by ring
    _≤Real.exp (-β*m/2)*Real.exp 8 := mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le
    _=_ := by rw [←Real.exp_add];congr 1;dsimp [m];ring

theorem flat_badPair_bound [Nonempty ι] {θ β : ℝ} (hθ : 0<θ) (hβ : 0≤β)
    (q : ι→SU2) {i j : ι} (hij : i≠j)
    (hqr : 4*θ/3≤‖quaternion (q i)-quaternion (q j)‖) :
    (∫v : SU2,badPair θ (q i) (q j) v*Real.exp (-β*energy q v))/
      flatPartition (Fintype.card ι) β≤Real.exp (8-2*β*θ^2/9) := by
  have hnum : Integrable (fun v : SU2=>badPair θ (q i) (q j) v*Real.exp (-β*energy q v)) volume :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _
      ((continuous_badPair θ (q i) (q j)).mul (by fun_prop))
  have hden : Integrable (fun v : SU2=>Real.exp (-β*energy q v)) volume :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have hi:=integral_mono hnum hden
    (fun v : SU2=>mul_le_of_le_one_left (Real.exp_pos (-β*energy q v)).le (badPair_bounds θ (q i) (q j) v).2)
  have hfirst : (∫v : SU2,badPair θ (q i) (q j) v*Real.exp (-β*energy q v))/
      flatPartition (Fintype.card ι) β≤partition β q (fun _=>0) 0/flatPartition (Fintype.card ι) β := by
    simpa only [partition,tiltedEnergy,zero_mul,sub_zero] using
      div_le_div_of_nonneg_right hi (flatPartition_pos _ _).le
  obtain ⟨v,hv,_⟩:=exists_minimum q (fun _=>0) 0
  simp only [tiltedEnergy,zero_mul,sub_zero] at hv
  have hE:=energy_pair_lower q hij v
  have hs := (sq_le_sq₀ (by positivity : (0:ℝ)≤4*θ/3) (norm_nonneg _)).mpr hqr
  have hm : 4*θ^2/9≤minimumValue q (fun _=>0) 0 := by linarith only [hE,hs,hv]
  apply (hfirst.trans (partition_minimum_bound hβ q)).trans
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_nonneg hβ (sub_nonneg.mpr hm)]

theorem badPair_partition_factor (θ β : ℝ) (q : ι→SU2) (r s : SU2) :
    (∫v : SU2,badPair θ r s v*Real.exp (-β*energy q v))/flatPartition (Fintype.card ι) β=
      ((∫v : SU2,badPair θ r s v*Real.exp (-β*energy q v))/partition β q (fun _=>0) 0)*
        (partition β q (fun _=>0) 0/flatPartition (Fintype.card ι) β) := by
  field_simp [(partition_pos β q (fun _=>0) 0).ne',(flatPartition_pos (Fintype.card ι) β).ne']

/-- One regular six-staple family, chosen before beta, distinguishes the two
normalizations quantitatively. At theta=p/sqrt(beta), the upper exponent is
8-2p^2/9 while the conditional lower bound stays1/20. -/
theorem exists_regular_star_two_normalizations {θ : ℝ} (hθ : 0<θ) (hθ1 : θ≤1) :
    ∃q : Fin 6→SU2,(∀i,‖quaternion (q i)-1‖≤θ) ∧ ∀β : ℝ,0≤β→
      (1/20:ℝ)≤(∫v : SU2,badPair θ (q 0) (q 1) v*Real.exp (-β*energy q v))/
        partition β q (fun _=>0) 0 ∧
      (∫v : SU2,badPair θ (q 0) (q 1) v*Real.exp (-β*energy q v))/
        flatPartition 6 β≤Real.exp (8-2*β*θ^2/9) := by
  obtain ⟨q,hq,hsep,_⟩:=exists_regular_star_bad_mass hθ hθ1 0
  refine ⟨q,hq,fun β hβ=>⟨conditional_badPair_lower hθ (q 0) (q 1) hsep β q,?_⟩⟩
  simpa using flat_badPair_bound hθ hβ q (by decide : (0:Fin 6)≠1) hsep

end Mettapedia.QuantumTheory.YangMills.WilsonStarBoundary
