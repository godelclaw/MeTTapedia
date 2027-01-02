import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedFiniteEnergy
import Mettapedia.QuantumTheory.YangMills.WilsonKernelOutputResponse
import Mettapedia.Analysis.PolynomialCutoff
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Boundary responses of a Wilson star with its reference partition retained

For finitely many unit SU(2) staples q_i, let E(v) = sum_i potential(q_i*v^{-1})
and Z_flat(beta) = exp(-beta*m)*Z(beta*m,1). Jensen's inequality and Haar
invariance give the fresh source bound

  integral exp(t*beta*E) * exp(-beta*E) / Z_flat(beta) <= exp(16*t),

for beta >= 0 and 0 <= t <= 1/2. The bound includes frustrated and zero-mean
staple configurations. The reference density has mass at most one; it is
not replaced by the normalized conditional law at the given staples.

The bad insertion uses the existing C4 scalar cutoff at total incident
energy delta. Its value is at most exp(8-beta*delta/2). Under independent
unit-frame staple rotations with coefficients c_i, its true second
boundary derivative is at most

  60000000 * beta * sum_i c_i^2 * exp(8-beta*delta/4)

when delta > 0 and beta*delta >= 1. The direct action contact and both
cutoff contacts are retained. At delta=p^2/beta, division by beta gives a
bound independent of beta and the number of staples. An energy source
rho*beta*E is also kept in the integral, with its exact partition ratio
and the same differentiated estimate at inverse temperature (1-rho)*beta.

The ordered three-link staple is identified with the Wilson plaquette
without commuting factors. The boundary-independent flat denominator is
explicit: expressing an activity through its conditional expectation
retains the boundary partition factor. These are original single-star
Haar estimates, not estimates for arbitrary generated interactions,
connected-region reconstruction, or the selected-current signed reserve.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Finset
open scoped Quaternion InnerProductSpace Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonStarActivity
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open SU2WilsonAveragedFiniteEnergy WilsonKernelOutputResponse

variable {ι : Type*} [Fintype ι]

private lemma ci {f : SU2 → ℝ} (hf : Continuous f) : Integrable f volume :=
  CompactTransferGap.IntegralKernel.integrable_continuous_fun _ hf

def energy (q : ι → SU2) (v : SU2) : ℝ := ∑ i, (1-pairing (q i) (quaternion v))

@[fun_prop] lemma continuous_energy (q : ι → SU2) : Continuous (energy q) := by
  unfold energy pairing
  fun_prop

lemma energy_nonneg (q : ι → SU2) (v : SU2) : 0 ≤ energy q v := by
  apply sum_nonneg
  intro i _
  have h := (abs_le.mp (abs_pairing_le (q i) (quaternion v))).2
  rw [norm_quaternion] at h
  linarith

lemma energy_eq_potential (q : ι → SU2) (v : SU2) :
    energy q v = ∑ i, SU2WilsonBlockIntegration.potential (q i*v⁻¹) := by
  simp only [energy, SU2WilsonBlockIntegration.Thermal.potential_eq,
    scalar_eq_quaternion_re, pairing_eq_re, quaternion_mul, SU2WilsonAveragedLinearization.quaternion_inv_star]

def flatPartition (m : ℕ) (β : ℝ) : ℝ := Real.exp (-β*m)*Z (β*m) 1

lemma flatPartition_pos (m : ℕ) (β : ℝ) : 0 < flatPartition m β :=
  mul_pos (Real.exp_pos _) (Z_pos _ _)

lemma integral_single (b : ℝ) (q : SU2) :
    (∫v : SU2, Real.exp (-b*(1-pairing q (quaternion v)))) = Real.exp (-b)*Z b 1 := by
  have hp (v : SU2) : pairing q (quaternion v)=pairing v (quaternion q) := real_inner_comm _ _
  simp_rw [hp, show ∀ x : ℝ, -b*(1-x)= -b+b*x by intro x;ring,Real.exp_add]
  rw [integral_const_mul]
  change Real.exp (-b)*Z b (quaternion q)=_
  have h:=Z_frame b q 1 1
  simpa only [frame_apply,inv_one,quaternion_one,mul_one] using congrArg (Real.exp (-b)*·) h

/-- Jensen and Haar invariance compare a frustrated star with the flat star. -/
theorem partition_le_flat [Nonempty ι] (b : ℝ) (q : ι → SU2) :
    (∫v : SU2, Real.exp (-b*energy q v)) ≤ flatPartition (Fintype.card ι) b := by
  let m : ℝ := Fintype.card ι
  have hm : 0<m := by dsimp [m];exact_mod_cast Fintype.card_pos
  have hw : (∑ i : ι, (1/m:ℝ))=1 := by simp [m,ne_of_gt hm]
  have hj (v : SU2) : Real.exp (-b*energy q v) ≤
      ∑i : ι,(1/m)*Real.exp (-(b*m)*(1-pairing (q i) (quaternion v))) := by
    have h:=convexOn_exp.map_sum_le (t:=univ) (w:=fun _ : ι=>(1/m:ℝ))
      (p:=fun i=> -(b*m)*(1-pairing (q i) (quaternion v)))
      (fun _ _=>by positivity) hw (fun _ _=>Set.mem_univ _)
    simp only [smul_eq_mul] at h
    convert h using 1
    congr 1
    simp only [energy,←Finset.mul_sum]
    field_simp
  have hi:=integral_mono (ci (by fun_prop)) (ci (by unfold pairing;fun_prop)) hj
  rw [integral_finsetSum _ (fun _ _=>ci (by unfold pairing;fun_prop))] at hi
  simp_rw [integral_const_mul,integral_single] at hi
  have he : (∑i : ι, (1/m)*(Real.exp (-(b*m))*Z (b*m) 1))=
      flatPartition (Fintype.card ι) b := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    change m*((1/m)*(Real.exp (-(b*m))*Z (b*m) 1))=_
    unfold flatPartition
    dsimp only [m] at *
    field_simp
  exact hi.trans_eq he

def referenceDensity (β : ℝ) (q : ι → SU2) (v : SU2) : ℝ :=
  Real.exp (-β*energy q v)/flatPartition (Fintype.card ι) β

lemma referenceDensity_pos (β : ℝ) (q : ι → SU2) (v : SU2) :
    0 < referenceDensity β q v := div_pos (Real.exp_pos _) (flatPartition_pos _ _)

@[fun_prop] lemma continuous_referenceDensity (β : ℝ) (q : ι → SU2) :
    Continuous (referenceDensity β q) := by unfold referenceDensity;fun_prop

lemma flat_ratio {β t : ℝ} (hβ : 0≤β) (ht : 0≤t) (ht1 : t≤1/2) (m : ℕ) :
    flatPartition m ((1-t)*β)/flatPartition m β ≤ Real.exp (16*t) := by
  have h:=kernel_mismatch_exp_moment_le (s:=β*m) (by positivity) ht ht1 (1:ℍ)
  have he (v : SU2) :
      Real.exp (t*(β*m)*(‖(1:ℍ)‖-pairing v 1))*rho (β*m) 1 v=
      (Real.exp (t*(β*m))/Z (β*m) 1)*weight (((1-t)*β)*m) 1 v := by
    simp only [rho,weight,ContinuousMap.coe_mk,norm_one,←mul_div_assoc]
    rw [←Real.exp_add]
    rw [div_mul_eq_mul_div,←Real.exp_add]
    congr 2
    ring
  simp_rw [he] at h
  rw [integral_const_mul] at h
  change (Real.exp (t*(β*m))/Z (β*m) 1)*Z (((1-t)*β)*m) 1≤_ at h
  convert h using 1
  unfold flatPartition
  rw [mul_div_mul_comm,←Real.exp_sub]
  have he : -((1-t)*β)*(m:ℝ)-(-β*m)=t*(β*m) := by ring
  rw [he]
  ring

/-- The flat-reference source estimate is uniform in every staple, including
frustrated and zero-mean configurations. Its mass need not be one. -/
theorem energy_exp_moment [Nonempty ι] {β t : ℝ} (hβ : 0≤β) (ht : 0≤t) (ht1 : t≤1/2)
    (q : ι → SU2) :
    (∫v : SU2, Real.exp (t*β*energy q v)*referenceDensity β q v)≤Real.exp (16*t) := by
  have he (v : SU2) : Real.exp (t*β*energy q v)*referenceDensity β q v=
      Real.exp (-((1-t)*β)*energy q v)/flatPartition (Fintype.card ι) β := by
    unfold referenceDensity
    rw [←mul_div_assoc,←Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [integral_div]
  exact (div_le_div_of_nonneg_right (partition_le_flat ((1-t)*β) q)
    (flatPartition_pos _ _).le).trans (flat_ratio hβ ht ht1 _)


lemma tangent_sq_le_energy (a : Frame) (q v : SU2) :
    tangentPair a (quaternion v) q^2 ≤ 2*(1-pairing q (quaternion v)) := by
  have ho : ⟪generator a*quaternion q,quaternion q⟫_ℝ=0 := by
    have h:=(quaternionRight q).inner_map_map (generator a) 1
    change ⟪generator a*quaternion q,1*quaternion q⟫_ℝ=⟪generator a,1⟫_ℝ at h
    simpa only [one_mul,Quaternion.inner_def,star_one,mul_one,generator_re] using h
  have he : tangentPair a (quaternion v) q=
      ⟪generator a*quaternion q,quaternion v-quaternion q⟫_ℝ := by
    rw [inner_sub_right,ho,sub_zero]
    rfl
  have h:=abs_real_inner_le_norm (generator a*quaternion q) (quaternion v-quaternion q)
  have hn : ‖generator a*quaternion q‖=1 := by simp [generator,norm_mul]
  rw [hn,one_mul,←he] at h
  have hh:=(sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h
  rw [sq_abs,norm_sub_sq_real,norm_quaternion,norm_quaternion,
    ←real_inner_comm (quaternion v) (quaternion q)] at hh
  change tangentPair a (quaternion v) q^2≤2*(1-⟪quaternion q,quaternion v⟫_ℝ)
  nlinarith only [hh]

def scoreMass (c : ι → ℝ) : ℝ := ∑ i,c i^2

def energyFirst (q : ι → SU2) (a : ι → Frame) (c : ι → ℝ) (v : SU2) : ℝ :=
  -∑i,c i*tangentPair (a i) (quaternion v) (q i)

def energySecond (q : ι → SU2) (c : ι → ℝ) (v : SU2) : ℝ :=
  ∑i,c i^2*pairing (q i) (quaternion v)

lemma energyFirst_sq (q : ι → SU2) (a : ι → Frame) (c : ι → ℝ) (v : SU2) :
    energyFirst q a c v^2 ≤ 2*scoreMass c*energy q v := by
  have h:=sum_mul_sq_le_sq_mul_sq univ c (fun i=>tangentPair (a i) (quaternion v) (q i))
  have hs : (∑i,tangentPair (a i) (quaternion v) (q i)^2)≤2*energy q v := by
    simpa only [energy,mul_sum] using sum_le_sum (fun i (_ : i∈(univ:Finset ι))=>
      tangent_sq_le_energy (a i) (q i) v)
  have hh:=mul_le_mul_of_nonneg_left hs (show 0≤scoreMass c by unfold scoreMass;positivity)
  simp only [energyFirst,neg_sq]
  exact h.trans (hh.trans_eq (by ring))

lemma energySecond_abs (q : ι → SU2) (c : ι → ℝ) (v : SU2) :
    |energySecond q c v| ≤ scoreMass c := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  have h:=abs_pairing_le (q i) (quaternion v)
  rw [norm_quaternion] at h
  exact mul_le_of_le_one_right (sq_nonneg _) h


open Mettapedia.Analysis.PolynomialCutoff

/-- A cutoff in the total incident Wilson energy. -/
def bad (δ x : ℝ) : ℝ := 1-cutoff (x/δ-1)

def scalarWeight (β δ x : ℝ) : ℝ := Real.exp (-β*x)*bad δ x

def scalarFirst (β δ x : ℝ) : ℝ :=
  Real.exp (-β*x)*(-β*bad δ x-jet 1 (x/δ-1)/δ)

def scalarSecond (β δ x : ℝ) : ℝ :=
  Real.exp (-β*x)*(β^2*bad δ x+2*β*jet 1 (x/δ-1)/δ-jet 2 (x/δ-1)/δ^2)

lemma scalar_derivative (β δ x : ℝ) :
    HasDerivAt (scalarWeight β δ) (scalarFirst β δ x) x := by
  have he:=((hasDerivAt_id x).const_mul (-β)).exp
  have hb:=(hasDerivAt_const x (1:ℝ)).sub
    ((hasDerivAt_jet 0 (by omega) (x/δ-1)).comp x ((hasDerivAt_id x).div_const δ |>.sub_const 1))
  convert! he.mul hb using 1
  dsimp [scalarWeight,scalarFirst,bad,cutoff]
  ring

lemma scalar_second_derivative (β δ x : ℝ) :
    HasDerivAt (scalarFirst β δ) (scalarSecond β δ x) x := by
  have he:=((hasDerivAt_id x).const_mul (-β)).exp
  have hb:=(hasDerivAt_const x (1:ℝ)).sub
    ((hasDerivAt_jet 0 (by omega) (x/δ-1)).comp x ((hasDerivAt_id x).div_const δ |>.sub_const 1))
  have hj:=(hasDerivAt_jet 1 (by omega) (x/δ-1)).comp x
    ((hasDerivAt_id x).div_const δ |>.sub_const 1)
  convert! he.mul ((hb.const_mul (-β)).sub (hj.div_const δ)) using 1
  dsimp [scalarFirst,scalarSecond,bad,cutoff]
  ring

@[fun_prop] lemma continuous_bad (δ : ℝ) : Continuous (bad δ) := by
  exact continuous_const.sub ((continuous_jet 0 (by omega)).comp (by fun_prop))

@[fun_prop] lemma continuous_scalarFirst (β δ : ℝ) : Continuous (scalarFirst β δ) := by
  unfold scalarFirst
  exact (by fun_prop : Continuous (fun x : ℝ=>Real.exp (-β*x))).mul
    ((continuous_const.mul (continuous_bad δ)).sub
      (((continuous_jet 1 (by omega)).comp (by fun_prop)).div_const δ))

@[fun_prop] lemma continuous_scalarSecond (β δ : ℝ) : Continuous (scalarSecond β δ) := by
  unfold scalarSecond
  exact (by fun_prop : Continuous (fun x : ℝ=>Real.exp (-β*x))).mul
    (((continuous_const.mul (continuous_bad δ)).add
      ((continuous_const.mul ((continuous_jet 1 (by omega)).comp (by fun_prop))).div_const δ)).sub
      (((continuous_jet 2 (by omega)).comp (by fun_prop)).div_const (δ^2)))

lemma bad_bounds (δ x : ℝ) : 0≤bad δ x ∧ bad δ x≤1 := by
  have h:=cutoff_bounds (x/δ-1)
  dsimp only [bad]
  constructor <;> linarith only [h.1,h.2]

private lemma jet_plateau {x : ℝ} (hx : x≤0) {k : ℕ} (hk : 0<k) : jet k x=0 := by
  change (if x≤0 then (if k=0 then 1 else 0) else _)=0
  simp only [hx,ite_true,ne_of_gt hk,ite_false]

lemma scalar_plateau {δ x : ℝ} (hδ : 0<δ) (hx : x≤δ) (β : ℝ) :
    scalarWeight β δ x=0 ∧ scalarFirst β δ x=0 ∧ scalarSecond β δ x=0 := by
  have h : x/δ-1≤0 := by rw [sub_nonpos];exact (div_le_one hδ).mpr hx
  simp [scalarWeight,scalarFirst,scalarSecond,bad,cutoff_of_nonpos h,
    jet_plateau h (by decide : 0<1),jet_plateau h (by decide : 0<2)]

lemma scalar_response_bounds {β δ : ℝ} (hβ : 0≤β) (hδ : 0<δ) (hscale : 1≤β*δ) (x : ℝ) :
    |scalarFirst β δ x|≤2000001*β*Real.exp (-β*x) ∧
    |scalarSecond β δ x|≤6000001*β^2*Real.exp (-β*x) := by
  have hb : |bad δ x|≤1 := by rw [abs_of_nonneg (bad_bounds δ x).1];exact (bad_bounds δ x).2
  have hj (k : ℕ) (hk : k≤4) : |jet k (x/δ-1)|≤2000000 := by
    simpa only [iteratedDeriv_cutoff k hk] using iteratedDeriv_bound k hk (x/δ-1)
  have hd : 1/δ≤β := (div_le_iff₀ hδ).mpr (by nlinarith only [hscale])
  have hj1 : |jet 1 (x/δ-1)/δ|≤2000000*β := by
    rw [abs_div,abs_of_pos hδ,div_eq_mul_inv]
    exact mul_le_mul (hj 1 (by omega)) (by simpa using hd) (inv_nonneg.mpr hδ.le) (by norm_num)
  have hj2 : |jet 2 (x/δ-1)/δ^2|≤2000000*β^2 := by
    rw [abs_div,abs_of_nonneg (sq_nonneg δ),div_eq_mul_inv,←inv_pow]
    exact mul_le_mul (hj 2 (by omega)) (pow_le_pow_left₀ (inv_nonneg.mpr hδ.le) (by simpa using hd) 2)
      (sq_nonneg _) (by norm_num)
  have hb1 : |(-β)*bad δ x|≤β := by
    rw [abs_mul,abs_neg,abs_of_nonneg hβ]
    exact mul_le_of_le_one_right hβ hb
  have hb2 : |β^2*bad δ x|≤β^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) hb
  have hj12 : |2*β*jet 1 (x/δ-1)/δ|≤4000000*β^2 := by
    rw [show 2*β*jet 1 (x/δ-1)/δ=(2*β)*(jet 1 (x/δ-1)/δ) by ring,abs_mul,
      abs_of_nonneg (by positivity : 0≤2*β)]
    nlinarith only [mul_le_mul_of_nonneg_left hj1 (show 0≤2*β by positivity)]
  constructor
  · rw [scalarFirst,abs_mul,abs_of_pos (Real.exp_pos _)]
    have h:=(abs_sub (-β*bad δ x) (jet 1 (x/δ-1)/δ)).trans (add_le_add hb1 hj1)
    nlinarith only [mul_le_mul_of_nonneg_left h (Real.exp_pos (-β*x)).le]
  · rw [scalarSecond,abs_mul,abs_of_pos (Real.exp_pos _)]
    have h:=(abs_sub (β^2*bad δ x+2*β*jet 1 (x/δ-1)/δ) (jet 2 (x/δ-1)/δ^2)).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hb2 hj12)) hj2)
    nlinarith only [mul_le_mul_of_nonneg_left h (Real.exp_pos (-β*x)).le]


/-- The genuine contact-plus-square expression for the second boundary response. -/
def secondNumerator (β δ : ℝ) (q : ι → SU2) (a : ι → Frame) (c : ι → ℝ) (v : SU2) : ℝ :=
  scalarSecond β δ (energy q v)*energyFirst q a c v^2+
  scalarFirst β δ (energy q v)*energySecond q c v

lemma secondNumerator_abs {β δ : ℝ} (hβ : 0≤β) (hδ : 0<δ) (hscale : 1≤β*δ)
    (q : ι → SU2) (a : ι → Frame) (c : ι → ℝ) (v : SU2) :
    |secondNumerator β δ q a c v| ≤
      β*scoreMass c*(12000002*(β*energy q v)+2000001)*Real.exp (-β*energy q v) := by
  have hs:=scalar_response_bounds hβ hδ hscale (energy q v)
  have hm : 0≤scoreMass c := sum_nonneg (fun _ _=>sq_nonneg _)
  have h1:=mul_le_mul hs.2 (energyFirst_sq q a c v) (sq_nonneg _) (by positivity)
  have h2:=mul_le_mul hs.1 (energySecond_abs q c v) (abs_nonneg _) (by positivity)
  calc
    _ ≤ |scalarSecond β δ (energy q v)| * energyFirst q a c v^2+
        |scalarFirst β δ (energy q v)| * |energySecond q c v| := by
      change |scalarSecond β δ (energy q v)*energyFirst q a c v^2+
        scalarFirst β δ (energy q v)*energySecond q c v|≤_
      apply (abs_add_le _ _).trans_eq
      rw [abs_mul (scalarSecond β δ (energy q v)) (energyFirst q a c v^2),
        abs_of_nonneg (sq_nonneg (energyFirst q a c v)),abs_mul]
    _ ≤ _ := by nlinarith only [h1,h2]

private lemma linear_envelope {x : ℝ} (hx : 0≤x) :
    12000002*x+2000001 ≤ 60000000*Real.exp (x/4) := by
  have h:=Real.add_one_le_exp (x/4)
  have he : 1≤Real.exp (x/4) := Real.one_le_exp_iff.mpr (by positivity)
  linarith only [h,he]

lemma secondNumerator_tail {β δ : ℝ} (hβ : 0≤β) (hδ : 0<δ) (hscale : 1≤β*δ)
    (q : ι → SU2) (a : ι → Frame) (c : ι → ℝ) (v : SU2) :
    |secondNumerator β δ q a c v|/flatPartition (Fintype.card ι) β ≤
      (60000000*β*scoreMass c*Real.exp (-β*δ/4))*
        (Real.exp ((1/2:ℝ)*β*energy q v)*referenceDensity β q v) := by
  have hm : 0≤scoreMass c := sum_nonneg (fun _ _=>sq_nonneg _)
  by_cases hx : energy q v≤δ
  · have h:=scalar_plateau hδ hx β
    simp only [secondNumerator,h.2.1,h.2.2,zero_mul,add_zero,abs_zero,zero_div]
    exact mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (referenceDensity_pos _ _ _).le)
  · have hx0:=energy_nonneg q v
    have hbδ : β*δ≤β*energy q v := mul_le_mul_of_nonneg_left (le_of_not_ge hx) hβ
    have he:=linear_envelope (mul_nonneg hβ hx0)
    have h:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (show 0≤β*scoreMass c by positivity))
      (Real.exp_pos (-β*energy q v)).le
    have h' := (secondNumerator_abs hβ hδ hscale q a c v).trans h
    have heq : β*scoreMass c*(60000000*Real.exp ((β*energy q v)/4))*Real.exp (-β*energy q v)=
        (60000000*β*scoreMass c)*Real.exp ((β*energy q v)/4-β*energy q v) := by
      rw [show -β*energy q v= -(β*energy q v) by ring,Real.exp_sub,Real.exp_neg]
      ring
    rw [heq] at h'
    have hE : Real.exp ((β*energy q v)/4-β*energy q v)≤
        Real.exp (-β*δ/4+((1/2:ℝ)*β*energy q v-β*energy q v)) :=
      Real.exp_le_exp.mpr (by linarith only [hbδ])
    have h'' := h'.trans (mul_le_mul_of_nonneg_left hE (by positivity))
    have hd:=div_le_div_of_nonneg_right h'' (flatPartition_pos (Fintype.card ι) β).le
    apply hd.trans_eq
    simp only [referenceDensity,Real.exp_add,Real.exp_sub,neg_mul,Real.exp_neg]
    ring

/-- Uniform second-response payment relative to the fixed flat-star partition.
The action contact and both cutoff contacts are included. -/
theorem integral_second_tail [Nonempty ι] {β δ : ℝ} (hβ : 0≤β) (hδ : 0<δ)
    (hscale : 1≤β*δ) (q : ι → SU2) (a : ι → Frame) (c : ι → ℝ) :
    (∫v : SU2, |secondNumerator β δ q a c v|)/flatPartition (Fintype.card ι) β ≤
      60000000*β*scoreMass c*Real.exp (8-β*δ/4) := by
  have hc : Continuous (fun v=>secondNumerator β δ q a c v) := by
    unfold secondNumerator energyFirst energySecond tangentPair pairing
    fun_prop
  have hm : 0≤scoreMass c := sum_nonneg (fun _ _=>sq_nonneg _)
  have hi:=integral_mono (ci (hc.abs.div_const _))
    (ci (by fun_prop)) (secondNumerator_tail hβ hδ hscale q a c)
  rw [integral_div,integral_const_mul] at hi
  have hM:=energy_exp_moment (t:=(1/2:ℝ)) hβ (by norm_num) (by norm_num) q
  norm_num only [show (16:ℝ)*(1/2)=8 by norm_num] at hM
  apply hi.trans
  have hh:=mul_le_mul_of_nonneg_left hM
    (show 0≤60000000*β*scoreMass c*Real.exp (-β*δ/4) by positivity)
  apply hh.trans_eq
  rw [mul_assoc,←Real.exp_add]
  congr 2
  ring


/-- Each boundary staple follows its own actual SU(2) rotation. -/
def rotate (q : ι → SU2) (a : ι → Frame) (c : ι → ℝ) (t : ℝ) : ι → SU2 :=
  fun i=>flow (a i) (c i*t)*q i

omit [Fintype ι] in
@[simp] lemma rotate_zero (q : ι → SU2) (a : ι → Frame) (c : ι → ℝ) : rotate q a c 0=q := by
  ext i
  simp [rotate]

lemma hasDerivAt_energy (q : ι → SU2) (a : ι → Frame) (c : ι → ℝ) (t : ℝ) (v : SU2) :
    HasDerivAt (fun r=>energy (rotate q a c r) v) (energyFirst (rotate q a c t) a c v) t := by
  have hi (i : ι) : HasDerivAt
      (fun r=>1-pairing (flow (a i) (c i*r)*q i) (quaternion v))
      (-c i*tangentPair (a i) (quaternion v) (flow (a i) (c i*t)*q i)) t := by
    have hc:=(Real.hasDerivAt_cos (c i*t)).comp t ((hasDerivAt_id t).const_mul (c i))
    have hs:=(Real.hasDerivAt_sin (c i*t)).comp t ((hasDerivAt_id t).const_mul (c i))
    simp_rw [pairing_flow]
    convert! (hasDerivAt_const t (1:ℝ)).sub
      ((hc.mul_const (pairing (q i) (quaternion v))).add
        (hs.mul_const (tangentPair (a i) (quaternion v) (q i)))) using 1
    rw [tangentPair_flow]
    ring
  have h:=HasDerivAt.sum (fun i (_ : i∈(univ:Finset ι))=>hi i)
  simpa only [energy,energyFirst,rotate,neg_mul,sum_neg_distrib,Finset.sum_apply,←Finset.sum_fn] using h

lemma hasDerivAt_energyFirst (q : ι → SU2) (a : ι → Frame) (c : ι → ℝ) (t : ℝ) (v : SU2) :
    HasDerivAt (fun r=>energyFirst (rotate q a c r) a c v)
      (energySecond (rotate q a c t) c v) t := by
  have hi (i : ι) : HasDerivAt
      (fun r=>c i*tangentPair (a i) (quaternion v) (flow (a i) (c i*r)*q i))
      (-c i^2*pairing (flow (a i) (c i*t)*q i) (quaternion v)) t := by
    have hc:=(Real.hasDerivAt_cos (c i*t)).comp t ((hasDerivAt_id t).const_mul (c i))
    have hs:=(Real.hasDerivAt_sin (c i*t)).comp t ((hasDerivAt_id t).const_mul (c i))
    simp_rw [tangentPair_flow]
    convert! (((hs.neg.mul_const (pairing (q i) (quaternion v))).add
      (hc.mul_const (tangentPair (a i) (quaternion v) (q i)))).const_mul (c i)) using 1
    rw [pairing_flow]
    ring
  have h:=(HasDerivAt.sum (fun i (_ : i∈(univ:Finset ι))=>hi i)).neg
  convert! h using 1
  · funext r
    simp only [energyFirst,rotate,Pi.neg_apply,Finset.sum_apply]
  · simp only [energySecond,rotate,neg_mul,sum_neg_distrib,neg_neg]

/-- The actual Haar insertion, divided by the fixed flat-star partition. -/
def activity (β δ : ℝ) (q : ι → SU2) : ℝ :=
  (∫v : SU2,scalarWeight β δ (energy q v))/flatPartition (Fintype.card ι) β

def activityFirst (β δ : ℝ) (q : ι → SU2) (a : ι → Frame) (c : ι → ℝ) : ℝ :=
  (∫v : SU2,scalarFirst β δ (energy q v)*energyFirst q a c v)/flatPartition (Fintype.card ι) β

def activitySecond (β δ : ℝ) (q : ι → SU2) (a : ι → Frame) (c : ι → ℝ) : ℝ :=
  (∫v : SU2,secondNumerator β δ q a c v)/flatPartition (Fintype.card ι) β

omit [Fintype ι] in
private lemma continuous_rotation (q : ι → SU2) (a : ι → Frame) (c : ι → ℝ) (i : ι) :
    Continuous (fun x : ℝ × SU2 => rotate q a c x.1 i) :=
  ((continuous_flow (a i)).comp (continuous_const.mul continuous_fst)).mul continuous_const

omit [Fintype ι] in
private lemma continuous_rotated_pairing (q : ι → SU2) (a : ι → Frame) (c : ι → ℝ) (i : ι) :
    Continuous (fun x : ℝ × SU2 => pairing (rotate q a c x.1 i) (quaternion x.2)) := by
  have h := continuous_pairing.comp
    ((continuous_rotation q a c i).prodMk (continuous_quaternion.comp continuous_snd))
  exact h

private lemma continuous_rotated_energy (q : ι → SU2) (a : ι → Frame) (c : ι → ℝ) :
    Continuous (fun x : ℝ × SU2 => energy (rotate q a c x.1) x.2) :=
  continuous_finsetSum _ (fun i _ => continuous_const.sub (continuous_rotated_pairing q a c i))

private lemma continuous_rotated_energyFirst (q : ι → SU2) (a : ι → Frame) (c : ι → ℝ) :
    Continuous (fun x : ℝ × SU2 => energyFirst (rotate q a c x.1) a c x.2) := by
  unfold energyFirst
  apply Continuous.neg
  apply continuous_finsetSum
  intro i _
  have ha : Continuous (fun _ : ℝ × SU2 => generator (a i)) := continuous_const
  have hc : Continuous (fun _ : ℝ × SU2 => c i) := continuous_const
  have h := (ha.mul (continuous_quaternion.comp (continuous_rotation q a c i))).inner
    (𝕜 := ℝ) (continuous_quaternion.comp continuous_snd)
  exact hc.mul h

lemma activity_derivative (β δ : ℝ) (q : ι → SU2) (a : ι → Frame) (c : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun r=>activity β δ (rotate q a c r))
      (activityFirst β δ (rotate q a c t) a c) t := by
  apply (Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous volume
    (fun r v=>scalarWeight β δ (energy (rotate q a c r) v))
    (fun r v=>scalarFirst β δ (energy (rotate q a c r) v)*energyFirst (rotate q a c r) a c v)
    ?_ ?_ ?_ t).div_const (flatPartition (Fintype.card ι) β)
  · have hs : Continuous (scalarWeight β δ) :=
      continuous_iff_continuousAt.mpr fun x => (scalar_derivative β δ x).continuousAt
    exact hs.comp (continuous_rotated_energy q a c)
  · exact ((continuous_scalarFirst β δ).comp (continuous_rotated_energy q a c)).mul
      (continuous_rotated_energyFirst q a c)
  · intro r v
    exact (scalar_derivative β δ _).comp r (h := fun t => energy (rotate q a c t) v)
      (hasDerivAt_energy q a c r v)

lemma activity_second_derivative (β δ : ℝ) (q : ι → SU2) (a : ι → Frame) (c : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun r=>activityFirst β δ (rotate q a c r) a c)
      (activitySecond β δ (rotate q a c t) a c) t := by
  apply (Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous volume
    (fun r v=>scalarFirst β δ (energy (rotate q a c r) v)*energyFirst (rotate q a c r) a c v)
    (fun r v=>secondNumerator β δ (rotate q a c r) a c v) ?_ ?_ ?_ t).div_const
      (flatPartition (Fintype.card ι) β)
  · exact ((continuous_scalarFirst β δ).comp (continuous_rotated_energy q a c)).mul
      (continuous_rotated_energyFirst q a c)
  · have he := continuous_rotated_energy q a c
    have h2 : Continuous (fun x : ℝ × SU2 => energySecond (rotate q a c x.1) c x.2) :=
      continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_rotated_pairing q a c i))
    exact (((continuous_scalarSecond β δ).comp he).mul
      ((continuous_rotated_energyFirst q a c).pow 2)).add
        (((continuous_scalarFirst β δ).comp he).mul h2)
  · intro r v
    convert! ((scalar_second_derivative β δ _).comp r (h := fun t => energy (rotate q a c t) v)
      (hasDerivAt_energy q a c r v)).mul
      (hasDerivAt_energyFirst q a c r v) using 1
    dsimp only [secondNumerator,Function.comp_def]
    ring

/-- True second derivative of the actual boundary activity. -/
theorem deriv_deriv_activity (β δ : ℝ) (q : ι → SU2) (a : ι → Frame) (c : ι → ℝ) (t : ℝ) :
    deriv (deriv (fun r=>activity β δ (rotate q a c r))) t=
      activitySecond β δ (rotate q a c t) a c := by
  have he : deriv (fun r=>activity β δ (rotate q a c r))=
      (fun r=>activityFirst β δ (rotate q a c r) a c) :=
    funext (fun r=>(activity_derivative β δ q a c r).deriv)
  rw [he]
  exact (activity_second_derivative β δ q a c t).deriv

/-- Constants precede the number of staples, boundary values and frames. -/
theorem boundary_second_tail [Nonempty ι] {β δ : ℝ} (hβ : 0≤β) (hδ : 0<δ) (hscale : 1≤β*δ)
    (q : ι → SU2) (a : ι → Frame) (c : ι → ℝ) (t : ℝ) :
    |deriv (deriv (fun r=>activity β δ (rotate q a c r))) t|≤
      60000000*β*scoreMass c*Real.exp (8-β*δ/4) := by
  rw [deriv_deriv_activity,activitySecond,abs_div,abs_of_pos (flatPartition_pos _ _)]
  exact (div_le_div_of_nonneg_right abs_integral_le_integral_abs
    (flatPartition_pos _ _).le).trans (integral_second_tail hβ hδ hscale _ a c)


lemma activity_nonneg (β δ : ℝ) (q : ι → SU2) : 0≤activity β δ q := by
  apply div_nonneg (integral_nonneg fun v=> ?_) (flatPartition_pos _ _).le
  exact mul_nonneg (Real.exp_pos _).le (bad_bounds _ _).1

/-- The undifferentiated activity has the stronger half-temperature tail. -/
theorem activity_tail [Nonempty ι] {β δ : ℝ} (hβ : 0≤β) (hδ : 0<δ) (q : ι → SU2) :
    activity β δ q ≤ Real.exp (8-β*δ/2) := by
  have hb (v : SU2) : bad δ (energy q v)≤
      Real.exp (-β*δ/2)*Real.exp ((1/2:ℝ)*β*energy q v) := by
    by_cases hx : energy q v≤δ
    · have h : energy q v/δ-1≤0 := by rw [sub_nonpos];exact (div_le_one hδ).mpr hx
      simp only [bad,cutoff_of_nonpos h,sub_self]
      positivity
    · apply (bad_bounds _ _).2.trans
      rw [←Real.exp_add,Real.one_le_exp_iff]
      nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hx) hβ]
  have hpoint (v : SU2) : scalarWeight β δ (energy q v)/flatPartition (Fintype.card ι) β≤
      Real.exp (-β*δ/2)*(Real.exp ((1/2:ℝ)*β*energy q v)*referenceDensity β q v) := by
    have h:=mul_le_mul_of_nonneg_right (hb v) (referenceDensity_pos β q v).le
    convert! h using 1 <;> dsimp [scalarWeight,referenceDensity] <;> ring
  have hi:=integral_mono (ci (by unfold scalarWeight;fun_prop)) (ci (by fun_prop)) hpoint
  rw [integral_div,integral_const_mul] at hi
  have hM:=energy_exp_moment (t:=(1/2:ℝ)) hβ (by norm_num) (by norm_num) q
  norm_num only [show (16:ℝ)*(1/2)=8 by norm_num] at hM
  apply hi.trans
  have h:=mul_le_mul_of_nonneg_left hM (Real.exp_pos (-β*δ/2)).le
  exact h.trans_eq (by rw [←Real.exp_add];congr 1;ring)

/-- Thermal normalization loses no inverse-temperature factor. -/
theorem boundary_second_thermal [Nonempty ι] {β p : ℝ} (hβ : 0<β) (hp : 1≤p^2)
    (q : ι → SU2) (a : ι → Frame) (c : ι → ℝ) (t : ℝ) :
    |deriv (deriv (fun r=>activity β (p^2/β) (rotate q a c r))) t|/β≤
      60000000*scoreMass c*Real.exp (8-p^2/4) := by
  have hδ : 0<p^2/β := div_pos (by linarith only [hp]) hβ
  have he : β*(p^2/β)=p^2 := by field_simp
  have h:=boundary_second_tail hβ.le hδ (by rw [he];exact hp) q a c t
  rw [he] at h
  apply (div_le_div_of_nonneg_right h hβ.le).trans_eq
  field_simp

/-- The boundary product is ordered: reversing the plaquette gives precisely
this staple, with no commuting of its three factors. -/
lemma potential_plaquette (v A B C : SU2) :
    SU2WilsonBlockIntegration.potential (v*A*B⁻¹*C⁻¹)=
      1-pairing (C*B*A⁻¹) (quaternion v) := by
  have hi (u : SU2) : SU2WilsonBlockIntegration.potential u⁻¹=
      SU2WilsonBlockIntegration.potential u := by
    simp only [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,
      SU2WilsonAveragedLinearization.quaternion_inv_star,Quaternion.re_star]
  rw [←hi (v*A*B⁻¹*C⁻¹)]
  have he : (v*A*B⁻¹*C⁻¹)⁻¹=(C*B*A⁻¹)*v⁻¹ := by group
  rw [he]
  simp only [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,
    pairing_eq_re,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star]

lemma energy_plaquettes (A B C : ι → SU2) (v : SU2) :
    energy (fun i=>C i*B i*(A i)⁻¹) v=
      ∑i,SU2WilsonBlockIntegration.potential (v*A i*(B i)⁻¹*(C i)⁻¹) := by
  simp only [energy,potential_plaquette]

/-- The reference normalizer is retained when expressing the insertion as a
conditional expectation. No lower bound on the frustrated partition is used. -/
theorem conditional_activity (β δ : ℝ) (q : ι → SU2) :
    ((∫v : SU2,Real.exp (-β*energy q v))/flatPartition (Fintype.card ι) β)*
      ((∫v : SU2,bad δ (energy q v)*Real.exp (-β*energy q v))/
        (∫v : SU2,Real.exp (-β*energy q v)))=activity β δ q := by
  have hp : 0<(∫v : SU2,Real.exp (-β*energy q v)) :=
    WilsonBlockElimination.partition_pos volume
      (⟨fun v=>Real.exp (-β*energy q v),by fun_prop⟩ : C(SU2,ℝ)) (fun _=>Real.exp_pos _)
  have he : (∫v : SU2,bad δ (energy q v)*Real.exp (-β*energy q v))=
      (∫v : SU2,scalarWeight β δ (energy q v)) := by
    apply integral_congr_ae
    exact ae_of_all _ (fun v=>mul_comm _ _)
  rw [he]
  unfold activity
  calc
    _ = ((∫v : SU2,Real.exp (-β*energy q v))/(∫v : SU2,Real.exp (-β*energy q v)))*
        ((∫v : SU2,scalarWeight β δ (energy q v))/flatPartition (Fintype.card ι) β) := by ring
    _ = _ := by rw [div_self hp.ne',one_mul]


/-- An energy source is kept inside the actual Wilson integral; the denominator
remains at the original inverse temperature. -/
def sourceActivity (β ρ δ : ℝ) (q : ι → SU2) : ℝ :=
  (∫v : SU2,Real.exp (ρ*β*energy q v)*scalarWeight β δ (energy q v))/
    flatPartition (Fintype.card ι) β

lemma sourceActivity_eq (β ρ δ : ℝ) (q : ι → SU2) :
    sourceActivity β ρ δ q=
      (flatPartition (Fintype.card ι) ((1-ρ)*β)/flatPartition (Fintype.card ι) β)*
        activity ((1-ρ)*β) δ q := by
  have he (v : SU2) : Real.exp (ρ*β*energy q v)*scalarWeight β δ (energy q v)=
      scalarWeight ((1-ρ)*β) δ (energy q v) := by
    unfold scalarWeight
    rw [←mul_assoc,←Real.exp_add]
    congr 2
    ring
  simp only [sourceActivity,he,activity]
  symm
  calc
    _ = (flatPartition (Fintype.card ι) ((1-ρ)*β)/flatPartition (Fintype.card ι) ((1-ρ)*β))*
        ((∫v : SU2,scalarWeight ((1-ρ)*β) δ (energy q v))/flatPartition (Fintype.card ι) β) := by ring
    _ = _ := by rw [div_self (flatPartition_pos _ _).ne',one_mul]

/-- A source and a bad insertion are paid together, with the exact reference
partition ratio. This is a fresh single-star estimate. -/
theorem sourceActivity_tail [Nonempty ι] {β ρ δ : ℝ} (hβ : 0≤β)
    (hρ : 0≤ρ) (hρ1 : ρ≤1/2) (hδ : 0<δ) (q : ι → SU2) :
    sourceActivity β ρ δ q≤Real.exp (16*ρ+8-(1-ρ)*β*δ/2) := by
  rw [sourceActivity_eq]
  have hβ' : 0≤(1-ρ)*β := mul_nonneg (by linarith only [hρ1]) hβ
  have h:=mul_le_mul (flat_ratio hβ hρ hρ1 (Fintype.card ι))
    (activity_tail hβ' hδ q) (activity_nonneg _ _ _) (Real.exp_pos _).le
  apply h.trans_eq
  rw [←Real.exp_add]
  congr 1
  ring

lemma sourceActivity_second (β ρ δ : ℝ) (q : ι → SU2) (a : ι → Frame) (c : ι → ℝ) (t : ℝ) :
    deriv (deriv (fun r=>sourceActivity β ρ δ (rotate q a c r))) t=
      (flatPartition (Fintype.card ι) ((1-ρ)*β)/flatPartition (Fintype.card ι) β)*
        activitySecond ((1-ρ)*β) δ (rotate q a c t) a c := by
  simp_rw [sourceActivity_eq]
  have he : deriv (fun r=>
      (flatPartition (Fintype.card ι) ((1-ρ)*β)/flatPartition (Fintype.card ι) β)*
        activity ((1-ρ)*β) δ (rotate q a c r))=
      (fun r=>(flatPartition (Fintype.card ι) ((1-ρ)*β)/flatPartition (Fintype.card ι) β)*
        activityFirst ((1-ρ)*β) δ (rotate q a c r) a c) := by
    funext r
    exact ((activity_derivative ((1-ρ)*β) δ q a c r).const_mul _).deriv
  rw [he]
  exact ((activity_second_derivative ((1-ρ)*β) δ q a c t).const_mul _).deriv

/-- Smallness survives the true second boundary derivative with the source
present. The flat normalizer is never replaced by a conditional bad mass. -/
theorem source_boundary_second_tail [Nonempty ι] {β ρ δ : ℝ} (hβ : 0≤β)
    (hρ : 0≤ρ) (hρ1 : ρ≤1/2) (hδ : 0<δ) (hscale : 1≤(1-ρ)*β*δ)
    (q : ι → SU2) (a : ι → Frame) (c : ι → ℝ) (t : ℝ) :
    |deriv (deriv (fun r=>sourceActivity β ρ δ (rotate q a c r))) t|≤
      60000000*((1-ρ)*β)*scoreMass c*Real.exp (16*ρ+8-(1-ρ)*β*δ/4) := by
  rw [sourceActivity_second,abs_mul,abs_of_pos
    (div_pos (flatPartition_pos _ _) (flatPartition_pos _ _))]
  have hβ' : 0≤(1-ρ)*β := mul_nonneg (by linarith only [hρ1]) hβ
  have h:=boundary_second_tail hβ' hδ hscale q a c t
  rw [deriv_deriv_activity] at h
  have hh:=mul_le_mul (flat_ratio hβ hρ hρ1 (Fintype.card ι)) h
    (abs_nonneg _) (Real.exp_pos _).le
  apply hh.trans_eq
  rw [mul_left_comm,←Real.exp_add]
  congr 2
  ring

end Mettapedia.QuantumTheory.YangMills.WilsonStarActivity
