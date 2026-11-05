/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonStarActivity

/-!
# Selected sources under the actual Wilson star conditional

A source on a weighted subset of the incident plaquettes changes the
length and direction of the staple sum. Both the actual conditional
partition and its true minimum are retained. A relative loss of at most
epsilon <= 1/2 in the staple-sum length costs at most 16 epsilon in the
entropy after the minimum shift, uniformly in temperature and staples.
A compatible filling with all incident plaquette potentials at most1/2
gives the explicit bound32t for0<=t<=1/4. The unshifted source costs at
most beta*t*(cardinality-norm of the staple sum)+32t; this actual
frustration term remains a boundary interaction.

The integral uses full probability Haar, without chart conditioning.
This is a local normalization estimate for an original Wilson conditional;
a comparable description of a generated prior is a separate obligation.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Finset MeasureTheory Set
open scoped Classical Quaternion InnerProductSpace Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonStarSource
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open SU2WilsonAveragedClassical SU2WilsonAveragedHessian SU2WilsonAveragedNormalizer
open WilsonStarActivity
variable {ι : Type*} [Fintype ι]

def center (q : ι → SU2) : ℍ := ∑i, quaternion (q i)
def sourceCenter (q : ι → SU2) (a : ι → ℝ) : ℍ := ∑i, a i • quaternion (q i)
def selectedEnergy (q : ι → SU2) (a : ι → ℝ) (v : SU2) : ℝ :=
  ∑i, a i * (1-pairing (q i) (quaternion v))
def tiltedEnergy (q : ι → SU2) (a : ι → ℝ) (t : ℝ) (v : SU2) : ℝ :=
  energy q v-t*selectedEnergy q a v
def tiltedCenter (q : ι → SU2) (a : ι → ℝ) (t : ℝ) : ℍ :=
  center q-t • sourceCenter q a
def minimumValue (q : ι → SU2) (a : ι → ℝ) (t : ℝ) : ℝ :=
  Fintype.card ι-t*(∑i,a i)-‖tiltedCenter q a t‖
def partition (β : ℝ) (q : ι → SU2) (a : ι → ℝ) (t : ℝ) : ℝ :=
  ∫v : SU2, Real.exp (-β*tiltedEnergy q a t v)

lemma tiltedEnergy_eq (q : ι → SU2) (a : ι → ℝ) (t : ℝ) (v : SU2) :
    tiltedEnergy q a t v=(Fintype.card ι-t*(∑i,a i))-pairing v (tiltedCenter q a t) := by
  simp only [tiltedEnergy,energy,selectedEnergy,tiltedCenter,center,sourceCenter,pairing,
    inner_sub_right,inner_sum,inner_smul_right,real_inner_comm (quaternion v),
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    mul_sub,Finset.mul_sum]
  ring

lemma minimumValue_le (q : ι → SU2) (a : ι → ℝ) (t : ℝ) (v : SU2) :
    minimumValue q a t≤tiltedEnergy q a t v := by
  rw [tiltedEnergy_eq]
  exact sub_le_sub_left ((abs_le.mp (abs_pairing_le v (tiltedCenter q a t))).2) _

lemma exists_pairing_norm (Q : ℍ) : ∃v : SU2, pairing v Q=‖Q‖ := by
  by_cases hQ : Q=0
  · exact ⟨1,by simp [hQ,pairing]⟩
  have hn : ‖Q‖≠0:=norm_ne_zero_iff.mpr hQ
  let w : Metric.sphere (0:ℍ) 1 := ⟨‖Q‖⁻¹ • Q,by
    simp only [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_of_nonneg (norm_nonneg Q),inv_mul_cancel₀ hn]⟩
  let v : SU2:=sphereHomeomorph.symm w
  have hv : quaternion v=‖Q‖⁻¹ • Q:=congrArg Subtype.val (sphereHomeomorph.apply_symm_apply w)
  refine ⟨v,?_⟩
  rw [pairing,hv,real_inner_smul_left,real_inner_self_eq_norm_sq]
  field_simp

/-- The displayed value is the true minimum, including a zero staple sum. -/
theorem exists_minimum (q : ι → SU2) (a : ι → ℝ) (t : ℝ) :
    ∃v : SU2, tiltedEnergy q a t v=minimumValue q a t ∧ IsMinOn (tiltedEnergy q a t) univ v := by
  obtain ⟨v,hv⟩:=exists_pairing_norm (tiltedCenter q a t)
  have he : tiltedEnergy q a t v=minimumValue q a t := by rw [tiltedEnergy_eq,hv];rfl
  exact ⟨v,he,fun w _=>he.trans_le (minimumValue_le q a t w)⟩

lemma partition_eq (β : ℝ) (q : ι → SU2) (a : ι → ℝ) (t : ℝ) :
    partition β q a t=Real.exp (-β*(Fintype.card ι-t*(∑i,a i)))*Z β (tiltedCenter q a t) := by
  unfold partition
  simp_rw [tiltedEnergy_eq,show ∀x y : ℝ,-β*(x-y)= -β*x+β*y by intros;ring,Real.exp_add]
  rw [integral_const_mul]
  rfl

lemma partition_pos (β : ℝ) (q : ι → SU2) (a : ι → ℝ) (t : ℝ) :
    0<partition β q a t := by rw [partition_eq];exact mul_pos (Real.exp_pos _) (Z_pos _ _)

def radialPartition (s : ℝ) : ℝ := Real.exp (-s)*Z s (1:ℍ)
lemma radialPartition_pos (s : ℝ) : 0<radialPartition s := mul_pos (Real.exp_pos _) (Z_pos _ _)

lemma radialPartition_integral (s : ℝ) :
    radialPartition s=∫v : SU2, Real.exp (-s*(1-pairing v 1)) := by
  simp_rw [show ∀x : ℝ,-s*(1-x)= -s+s*x by intros;ring,Real.exp_add]
  rw [integral_const_mul]
  rfl

lemma radialPartition_antitone : Antitone radialPartition := by
  intro a b hab
  rw [radialPartition_integral,radialPartition_integral]
  apply integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by unfold pairing;fun_prop))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by unfold pairing;fun_prop))
  intro v
  apply Real.exp_le_exp.mpr
  have hp : 0≤1-pairing v 1 := by
    have h:=(abs_le.mp (abs_pairing_le v (1:ℍ))).2
    rw [norm_one] at h
    linarith
  nlinarith

lemma radialPartition_ratio {s ε : ℝ} (hs : 0≤s) (hε : 0≤ε) (hε1 : ε≤1/2) :
    radialPartition ((1-ε)*s)/radialPartition s≤Real.exp (16*ε) := by
  simpa only [flatPartition,Nat.cast_one,mul_one,radialPartition] using
    WilsonStarActivity.flat_ratio hs hε hε1 1

lemma Z_scale (s : ℝ) (Q : ℍ) : Z s Q=Z (s*‖Q‖) 1 := by
  rw [Z_eq_radial]
  unfold Z
  congr 1
  funext v
  simp only [weight,ContinuousMap.coe_mk,pairing,inner_smul_right]
  congr 1
  ring

lemma centered_partition (β : ℝ) (q : ι → SU2) (a : ι → ℝ) (t : ℝ) :
    Real.exp (β*minimumValue q a t)*partition β q a t=
      radialPartition (β*‖tiltedCenter q a t‖) := by
  rw [partition_eq,←mul_assoc,←Real.exp_add,Z_scale]
  unfold minimumValue radialPartition
  congr 1
  congr 1
  ring

/-- The source may rotate the mean; only radial loss enters this entropy bound. -/
theorem centered_ratio_le {β ε : ℝ} (hβ : 0≤β) (hε : 0≤ε) (hε1 : ε≤1/2)
    (q : ι → SU2) (a : ι → ℝ) (t : ℝ)
    (hkeep : (1-ε)*‖center q‖≤‖tiltedCenter q a t‖) :
    (Real.exp (β*minimumValue q a t)*partition β q a t)/
      (Real.exp (β*minimumValue q a 0)*partition β q a 0)≤Real.exp (16*ε) := by
  rw [centered_partition,centered_partition]
  simp only [tiltedCenter,zero_smul,sub_zero]
  have hm : (1-ε)*(β*‖center q‖)≤β*‖tiltedCenter q a t‖ := by
    nlinarith only [mul_le_mul_of_nonneg_left hkeep hβ]
  exact (div_le_div_of_nonneg_right (radialPartition_antitone hm)
    (radialPartition_pos _).le).trans (radialPartition_ratio (mul_nonneg hβ (norm_nonneg _)) hε hε1)

/-- Normalized local source entropy with its actual minimum shift retained. -/
theorem log_partition_ratio {β ε : ℝ} (hβ : 0≤β) (hε : 0≤ε) (hε1 : ε≤1/2)
    (q : ι → SU2) (a : ι → ℝ) (t : ℝ)
    (hkeep : (1-ε)*‖center q‖≤‖tiltedCenter q a t‖) :
    Real.log (partition β q a t/partition β q a 0)-
      β*(minimumValue q a 0-minimumValue q a t)≤16*ε := by
  have h:=Real.log_le_log (div_pos
    (mul_pos (Real.exp_pos _) (partition_pos β q a t))
    (mul_pos (Real.exp_pos _) (partition_pos β q a 0))) (centered_ratio_le hβ hε hε1 q a t hkeep)
  rw [Real.log_exp,Real.log_div (mul_pos (Real.exp_pos _) (partition_pos β q a t)).ne'
    (mul_pos (Real.exp_pos _) (partition_pos β q a 0)).ne',
    Real.log_mul (Real.exp_pos _).ne' (partition_pos β q a t).ne',
    Real.log_mul (Real.exp_pos _).ne' (partition_pos β q a 0).ne',Real.log_exp,Real.log_exp] at h
  rw [Real.log_div (partition_pos β q a t).ne' (partition_pos β q a 0).ne']
  linarith

lemma sourceCenter_norm_le (q : ι → SU2) (a : ι → ℝ)
    (ha : ∀i,0≤a i) (ha1 : ∀i,a i≤1) : ‖sourceCenter q a‖≤Fintype.card ι := by
  apply (norm_sum_le _ _).trans
  calc
    (∑i,‖a i • quaternion (q i)‖) = ∑i,a i := by
      simp only [norm_smul,norm_quaternion,mul_one,Real.norm_eq_abs,abs_of_nonneg (ha _)]
    _≤∑_i : ι,(1:ℝ) := sum_le_sum (fun i _=>ha1 i)
    _=_ := by simp

/-- A common compatible filling controls the length of the actual staple sum. -/
theorem center_norm_ge (q : ι → SU2) (v : SU2) {c : ℝ}
    (hc : ∀i,c≤pairing v (quaternion (q i))) :
    c*(Fintype.card ι:ℝ)≤‖center q‖ := by
  have hsum:=sum_le_sum (fun i (_ : i∈(univ : Finset ι))=>hc i)
  have he : (∑i,pairing v (quaternion (q i)))=pairing v (center q) := by
    simp only [pairing,center,inner_sum]
  rw [he] at hsum
  simp only [sum_const,card_univ,nsmul_eq_mul] at hsum
  have hh : c*(Fintype.card ι:ℝ)≤pairing v (center q) := by
    simpa only [mul_comm] using hsum
  exact hh.trans ((abs_le.mp (abs_pairing_le v (center q))).2)

lemma source_preserves_center {c t : ℝ} (hc : 0<c) (ht : 0≤t)
    (q : ι → SU2) (a : ι → ℝ) (ha : ∀i,0≤a i) (ha1 : ∀i,a i≤1)
    (hcenter : c*(Fintype.card ι:ℝ)≤‖center q‖) :
    (1-t/c)*‖center q‖≤‖tiltedCenter q a t‖ := by
  have htri:=norm_sub_norm_le (center q) (t • sourceCenter q a)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at htri
  have hmass:=mul_le_mul_of_nonneg_left (sourceCenter_norm_le q a ha ha1) ht
  have hscale:=mul_le_mul_of_nonneg_left hcenter (div_nonneg ht hc.le)
  have he : (t/c)*(c*(Fintype.card ι:ℝ))=t*(Fintype.card ι:ℝ) := by field_simp
  rw [he] at hscale
  change _≤‖center q-t • sourceCenter q a‖
  nlinarith only [htri,hmass,hscale]

/-- Fractional selected plaquette sources, with a uniform coherence constant. -/
theorem log_partition_ratio_of_coherence {β c t : ℝ} (hβ : 0≤β)
    (hc : 0<c) (ht : 0≤t) (htc : t≤c/2)
    (q : ι → SU2) (a : ι → ℝ) (ha : ∀i,0≤a i) (ha1 : ∀i,a i≤1)
    (hcenter : c*(Fintype.card ι:ℝ)≤‖center q‖) :
    Real.log (partition β q a t/partition β q a 0)-
      β*(minimumValue q a 0-minimumValue q a t)≤16*t/c := by
  have hsmall : t/c≤1/2 := (div_le_iff₀ hc).mpr (by linarith)
  simpa only [mul_div_assoc] using log_partition_ratio hβ (div_nonneg ht hc.le) hsmall q a t
    (source_preserves_center hc ht q a ha ha1 hcenter)

/-- A regular compatible filling gives entropy at most 32t for 0<=t<=1/4.
The minimum shift remains in the actual normalized Haar partition ratio. -/
theorem log_partition_ratio_regular {β t : ℝ} (hβ : 0≤β) (ht : 0≤t) (ht1 : t≤1/4)
    (q : ι → SU2) (a : ι → ℝ) (ha : ∀i,0≤a i) (ha1 : ∀i,a i≤1)
    (v : SU2) (hregular : ∀i,SU2WilsonBlockIntegration.potential (q i*v⁻¹)≤1/2) :
    Real.log (partition β q a t/partition β q a 0)-
      β*(minimumValue q a 0-minimumValue q a t)≤32*t := by
  have hcenter : (1/2:ℝ)*(Fintype.card ι:ℝ)≤‖center q‖ := by
    apply center_norm_ge q v
    intro i
    rw [pairing_quaternion]
    linarith only [hregular i]
  have h:=log_partition_ratio_of_coherence hβ (by norm_num : (0:ℝ)<1/2) ht
    (by linarith : t≤(1/2:ℝ)/2) q a ha ha1 hcenter
  convert h using 1
  ring

lemma selectedEnergy_plaquettes (A B C : ι → SU2) (a : ι → ℝ) (v : SU2) :
    selectedEnergy (fun i=>C i*B i*(A i)⁻¹) a v=
      ∑i,a i*SU2WilsonBlockIntegration.potential (v*A i*(B i)⁻¹*(C i)⁻¹) := by
  simp only [selectedEnergy,potential_plaquette]

/-- Exact dictionary to the exponential source under the Wilson conditional. -/
theorem partition_source_ratio (β : ℝ) (q : ι → SU2) (a : ι → ℝ) (t : ℝ) :
    partition β q a t/partition β q a 0=
      (∫v : SU2, Real.exp (t*β*selectedEnergy q a v)*Real.exp (-β*energy q v))/
        (∫v : SU2,Real.exp (-β*energy q v)) := by
  have he (v : SU2) : Real.exp (-β*tiltedEnergy q a t v)=
      Real.exp (t*β*selectedEnergy q a v)*Real.exp (-β*energy q v) := by
    rw [←Real.exp_add]
    congr 1
    unfold tiltedEnergy
    ring
  unfold partition
  simp_rw [he]
  simp only [tiltedEnergy,zero_mul,sub_zero]

/-- The generated one-link interaction keeps its classical and entropic terms. -/
theorem freeEnergy_split (β : ℝ) (q : ι → SU2) (a : ι → ℝ) (t : ℝ) :
    -Real.log (partition β q a t)=β*minimumValue q a t-
      Real.log (radialPartition (β*‖tiltedCenter q a t‖)) := by
  have h:=congrArg Real.log (centered_partition β q a t)
  rw [Real.log_mul (Real.exp_pos _).ne' (partition_pos β q a t).ne',Real.log_exp] at h
  linarith

lemma selectedEnergy_bounds (q : ι → SU2) (a : ι → ℝ)
    (ha : ∀i,0≤a i) (ha1 : ∀i,a i≤1) (v : SU2) :
    0≤selectedEnergy q a v ∧ selectedEnergy q a v≤energy q v := by
  have hE (i : ι) : 0≤1-pairing (q i) (quaternion v) := by
    have h:=(abs_le.mp (abs_pairing_le (q i) (quaternion v))).2
    rw [norm_quaternion] at h
    linarith
  exact ⟨sum_nonneg (fun i _=>mul_nonneg (ha i) (hE i)),
    sum_le_sum (fun i _=>mul_le_of_le_one_left (hE i) (ha1 i))⟩

/-- Selected sources spend at most a fraction t of the actual star frustration. -/
theorem minimum_drop_le {t : ℝ} (ht : 0≤t) (ht1 : t≤1)
    (q : ι → SU2) (a : ι → ℝ) (ha : ∀i,0≤a i) (ha1 : ∀i,a i≤1) :
    minimumValue q a 0-minimumValue q a t≤t*minimumValue q a 0 := by
  obtain ⟨v,hv,_⟩:=exists_minimum q a t
  have hbase:=minimumValue_le q a 0 v
  simp only [tiltedEnergy,zero_mul,sub_zero] at hbase
  have hbound:=(selectedEnergy_bounds q a ha ha1 v).2
  have hmul:=mul_le_mul_of_nonneg_left hbound ht
  have hmin:=mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr ht1)
  unfold tiltedEnergy at hv
  nlinarith only [hmul,hmin,hv]

/-- The retained boundary cost is explicit, rather than absorbed into an
unproved temperature-independent entropy constant. -/
theorem log_source_le_frustration {β t : ℝ} (hβ : 0≤β) (ht : 0≤t) (ht1 : t≤1/4)
    (q : ι → SU2) (a : ι → ℝ) (ha : ∀i,0≤a i) (ha1 : ∀i,a i≤1)
    (v : SU2) (hregular : ∀i,SU2WilsonBlockIntegration.potential (q i*v⁻¹)≤1/2) :
    Real.log (partition β q a t/partition β q a 0)≤
      β*t*((Fintype.card ι:ℝ)-‖center q‖)+32*t := by
  have he:=log_partition_ratio_regular hβ ht ht1 q a ha ha1 v hregular
  have hm:=mul_le_mul_of_nonneg_left
    (minimum_drop_le ht (by linarith : t≤1) q a ha ha1) hβ
  simp only [minimumValue,zero_mul,sub_zero,tiltedCenter,zero_smul] at he hm
  nlinarith only [he,hm]

end Mettapedia.QuantumTheory.YangMills.WilsonStarSource
