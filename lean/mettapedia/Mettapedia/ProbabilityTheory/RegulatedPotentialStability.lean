/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Regulated log-potential responses do not imply Gibbs stability

Let `A(t) = 1 - cos t` and `R_beta(t) = -beta * A(t)^2`. For every fixed
`c > 0` and every `beta > 0`, the curvature regulator gives

* `beta * exp(-c*beta*A) * abs(R_beta) <= 2/c^2`;
* `beta * (exp(-c*beta*A) * R_beta')^2 <= 6/c^3`;
* `exp(-c*beta*A) * abs(R_beta'') <= 6/c`.

Thus the response weights `1`, `beta^(-1/2)` and `beta^(-1)` give entries
of order `1/beta`, uniformly in the angle. The regulator is held at the
base angle rather than differentiated.

Nevertheless, fix any probability reference measure assigning positive mass
to `{A >= 3/2}`. For every positive response tolerance, every coupling
threshold and every finite proposed source bound, there is a larger beta
with all three responses below the tolerance, while the exact Gibbs law
with density proportional to `exp(-beta*A-R_beta)` exceeds that source
bound. All complementary values of the angle are integrated. A reference
positive on every nonempty open set satisfies the mass hypothesis.

This is a counterexample to an inference from regulated log-potential
responses alone. A particular generated family can have additional
stability properties; these must remain explicit in an integration
contract, or one must instead control the corresponding density activity.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Mettapedia.ProbabilityTheory.RegulatedPotentialStability

def energy (t : ℝ) : ℝ := 1-Real.cos t

lemma energy_nonneg (t : ℝ) : 0≤energy t := by
  unfold energy
  linarith only [Real.cos_le_one t]

lemma sin_sq_le_energy (t : ℝ) : (Real.sin t)^2≤2*energy t := by
  unfold energy
  nlinarith only [Real.sin_sq_add_cos_sq t,sq_nonneg (1-Real.cos t)]

def perturbation (β t : ℝ) : ℝ := -β*(energy t)^2

lemma perturbation_first (β t : ℝ) :
    HasDerivAt (perturbation β) (-2*β*energy t*Real.sin t) t := by
  have h : HasDerivAt energy (Real.sin t) t := by
    convert! (hasDerivAt_const t (1:ℝ)).sub (Real.hasDerivAt_cos t) using 1
    simp
  convert! (h.pow 2).const_mul (-β) using 1
  ring_nf

lemma perturbation_second (β t : ℝ) :
    HasDerivAt (deriv (perturbation β))
      (-2*β*((Real.sin t)^2+energy t*Real.cos t)) t := by
  have h : HasDerivAt energy (Real.sin t) t := by
    convert! (hasDerivAt_const t (1:ℝ)).sub (Real.hasDerivAt_cos t) using 1
    simp
  have he : deriv (perturbation β)=fun x=>-2*β*energy x*Real.sin x :=
    funext (fun x=>(perturbation_first β x).deriv)
  rw [he]
  convert! (h.const_mul (-2*β)).mul (Real.hasDerivAt_sin t) using 1
  ring_nf

lemma polynomial_exp_bound {c x : ℝ} (hc : 0<c) (hx : 0≤x) (k : ℕ) :
    Real.exp (-c*x)*x^k≤(k.factorial:ℝ)/c^k := by
  have h:=Real.pow_div_factorial_le_exp (c*x) (mul_nonneg hc.le hx) k
  have hfac : (0:ℝ)<k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h1 : (c*x)^k≤(k.factorial:ℝ)*Real.exp (c*x) :=
    by simpa only [mul_comm] using (div_le_iff₀ hfac).mp h
  have h2:=mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-c*x)).le
  have he : Real.exp (-c*x)*Real.exp (c*x)=1 := by
    rw [←Real.exp_add]
    simp
  rw [mul_pow] at h2
  have h3 : c^k*(Real.exp (-c*x)*x^k)≤(k.factorial:ℝ) := by
    calc
      _ = Real.exp (-c*x)*(c^k*x^k) := by ring_nf
      _ ≤ Real.exp (-c*x)*((k.factorial:ℝ)*Real.exp (c*x)) := h2
      _ = (k.factorial:ℝ) := by rw [←mul_assoc,mul_right_comm,he,one_mul]
  exact (le_div_iff₀ (pow_pos hc k)).mpr (by simpa only [mul_comm] using h3)

theorem regulated_value {c β : ℝ} (hc : 0<c) (hβ : 0<β) (t : ℝ) :
    β*(Real.exp (-c*β*energy t)*|perturbation β t|)≤2/c^2 := by
  have h:=polynomial_exp_bound hc (mul_nonneg hβ.le (energy_nonneg t)) 2
  norm_num at h
  rw [perturbation,abs_mul,abs_of_nonpos (neg_nonpos.mpr hβ.le),abs_of_nonneg (sq_nonneg _)]
  convert! h using 1
  ring_nf

theorem regulated_first {c β : ℝ} (hc : 0<c) (hβ : 0<β) (t : ℝ) :
    β*(Real.exp (-c*β*energy t)*deriv (perturbation β) t)^2≤6/c^3 := by
  rw [(perturbation_first β t).deriv,mul_pow]
  have hs:=sin_sq_le_energy t
  have h:=polynomial_exp_bound (mul_pos (by norm_num : (0:ℝ)<2) hc)
    (mul_nonneg hβ.le (energy_nonneg t)) 3
  norm_num at h
  have he : Real.exp (-c*β*energy t)^2=Real.exp (-(2*c)*(β*energy t)) := by
    rw [←Real.exp_nat_mul]
    congr 1
    ring_nf
  rw [he]
  have hm:=mul_le_mul_of_nonneg_left hs
    (show 0≤4*β^3*Real.exp (-(2*c)*(β*energy t))*(energy t)^2 by positivity)
  have h8:=mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤8)
  calc
    _ = (4*β^3*Real.exp (-(2*c)*(β*energy t))*(energy t)^2)*(Real.sin t)^2 := by ring_nf
    _ ≤ (4*β^3*Real.exp (-(2*c)*(β*energy t))*(energy t)^2)*(2*energy t) := hm
    _ = 8*(Real.exp (-(2*c)*(β*energy t))*(β*energy t)^3) := by ring_nf
    _ ≤ 8*(6/(2*c)^3) := by simpa only [neg_mul] using h8
    _ = 6/c^3 := by ring_nf

theorem regulated_second {c β : ℝ} (hc : 0<c) (hβ : 0<β) (t : ℝ) :
    Real.exp (-c*β*energy t)*|deriv (deriv (perturbation β)) t|≤6/c := by
  rw [(perturbation_second β t).deriv,abs_mul,abs_mul,
    abs_of_nonpos (by norm_num : (-2:ℝ)≤0),abs_of_pos hβ]
  norm_num only [neg_neg]
  have ha : |(Real.sin t)^2+energy t*Real.cos t|≤3*energy t := by
    calc
      _ ≤ |(Real.sin t)^2|+|energy t*Real.cos t| := abs_add_le _ _
      _ = (Real.sin t)^2+energy t*|Real.cos t| := by
        rw [abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_nonneg (energy_nonneg t)]
      _ ≤ 2*energy t+energy t*1 := add_le_add (sin_sq_le_energy t)
        (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (energy_nonneg t))
      _ = 3*energy t := by ring_nf
  have h:=polynomial_exp_bound hc (mul_nonneg hβ.le (energy_nonneg t)) 1
  norm_num at h
  calc
    _ ≤ Real.exp (-c*β*energy t)*(2*β*(3*energy t)) := by
      gcongr
    _ = 6*(Real.exp (-c*(β*energy t))*(β*energy t)) := by ring_nf
    _ ≤ 6*(1/c)  := by simpa only [neg_mul,one_div] using mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤6)
    _ = 6/c := by ring_nf

/-- The three response weights are one, beta^(-1/2) and beta^(-1).
The middle inequality is stated without a square root. -/
def SmallResponses (c β ε : ℝ) (R : ℝ → ℝ) : Prop :=
  ∀t : ℝ,
    Real.exp (-c*β*energy t)*|R t|≤ε ∧
    (Real.exp (-c*β*energy t)*deriv R t)^2≤β*ε^2 ∧
    Real.exp (-c*β*energy t)*|deriv (deriv R) t|≤β*ε

theorem exists_smallResponses {c ε : ℝ} (hc : 0<c) (hε : 0<ε)
    (B : ℝ) : ∃β : ℝ,1≤β ∧ B≤β ∧ SmallResponses c β ε (perturbation β) := by
  let a : ℝ:=2/(c^2*ε)
  let b : ℝ:=6/(c*ε)
  let d : ℝ:=6/(c^3*ε^2)
  have ha : 0<a:=by dsimp [a];positivity
  have hb : 0<b:=by dsimp [b];positivity
  have hd : 0<d:=by dsimp [d];positivity
  let β : ℝ:=1+|B|+a+b+d
  have hβ1 : 1≤β:=by dsimp [β];linarith only [abs_nonneg B,ha,hb,hd]
  have hβ : 0<β:=lt_of_lt_of_le zero_lt_one hβ1
  have hB : B≤β:=by dsimp [β];linarith only [le_abs_self B,ha,hb,hd]
  have hA : a≤β:=by dsimp [β];linarith only [abs_nonneg B,hb,hd]
  have hD : d≤β:=by dsimp [β];linarith only [abs_nonneg B,ha,hb]
  have hC : b≤β:=by dsimp [β];linarith only [abs_nonneg B,ha,hd]
  have hA' : 2/c^2≤β*ε := by
    dsimp [a] at hA
    have h:= (div_le_iff₀ (mul_pos (sq_pos_of_pos hc) hε)).mp hA
    apply (div_le_iff₀ (sq_pos_of_pos hc)).mpr
    nlinarith only [h]
  have hC' : 6/c≤β*ε := by
    dsimp [b] at hC
    have h:= (div_le_iff₀ (mul_pos hc hε)).mp hC
    apply (div_le_iff₀ hc).mpr
    nlinarith only [h]
  have hD' : 6/c^3≤β*ε^2 := by
    dsimp [d] at hD
    have h:= (div_le_iff₀ (mul_pos (pow_pos hc 3) (sq_pos_of_pos hε))).mp hD
    apply (div_le_iff₀ (pow_pos hc 3)).mpr
    nlinarith only [h]
  have hsq : β≤β^2:=by nlinarith only [hβ1,mul_nonneg hβ.le (sub_nonneg.mpr hβ1)]
  refine ⟨β,hβ1,hB,?_⟩
  · intro t
    refine ⟨?_,?_,(regulated_second hc hβ t).trans hC'⟩
    · apply le_of_mul_le_mul_left ((regulated_value hc hβ t).trans hA') hβ
    · apply le_of_mul_le_mul_left ?_ hβ
      calc
        _ ≤ 6/c^3 := regulated_first hc hβ t
        _ ≤ β*ε^2 := hD'
        _ ≤ β^2*ε^2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg ε)
        _ = β*(β*ε^2) := by ring_nf

lemma energy_le_two (t : ℝ) : energy t≤2 := by
  unfold energy
  linarith only [Real.neg_one_le_cos t]

def gibbsLaw (μ : Measure ℝ) (β : ℝ) : Measure ℝ :=
  μ.tilted (fun t=>-β*energy t-perturbation β t)

lemma integrable_weight (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : 0≤β) :
    Integrable (fun t=>Real.exp (-β*energy t-perturbation β t)) μ := by
  apply (integrable_const (Real.exp (2*β))).mono' ((by fun_prop [energy,perturbation] : Continuous (fun t=>Real.exp (-β*energy t-perturbation β t))).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have h0:=energy_nonneg t
  have h2:=energy_le_two t
  have hm:=mul_nonneg h0 (sub_nonneg.mpr h2)
  unfold perturbation
  nlinarith only [mul_nonneg hβ (by nlinarith only [h0,h2,hm] : 0≤2-((energy t)^2-energy t))]

lemma gibbsLaw_probability (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : 0≤β) : IsProbabilityMeasure (gibbsLaw μ β) :=
  isProbabilityMeasure_tilted (integrable_weight μ hβ)

lemma continuous_bad_probability (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : 0≤β)
    (hcore : 1≤μ.real {t | (3/2:ℝ)≤energy t}*Real.exp (3*β/4)) :
    (1/2:ℝ)≤(gibbsLaw μ β).real {t | (1/2:ℝ)<energy t} := by
  let C : Set ℝ:={t | (3/2:ℝ)≤energy t}
  let G : Set ℝ:={t | energy t≤(1/2:ℝ)}
  let w : ℝ → ℝ:=fun t=>Real.exp (-β*energy t-perturbation β t)
  have hC : MeasurableSet C:=by dsimp [C,energy];measurability
  have hG : MeasurableSet G:=by dsimp [G,energy];measurability
  have hi : Integrable w μ:=integrable_weight μ hβ
  have hz : 0<∫t,w t ∂μ:=integral_exp_pos hi
  have hlow : μ.real C*Real.exp (3*β/4)≤∫t in C,w t ∂μ := by
    have h:=setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hC
      (f:=fun _=>Real.exp (3*β/4)) (g:=w) (by
        intro t ht
        apply Real.exp_le_exp.mpr
        change (3/2:ℝ)≤energy t at ht
        dsimp [w,perturbation]
        have h2:=sq_nonneg (energy t-3/2)
        nlinarith only [mul_nonneg hβ (by nlinarith only [ht,h2] : 0≤(energy t)^2-energy t-3/4)])
    simpa only [setIntegral_const,smul_eq_mul] using h
  have hsub : C⊆Gᶜ:=by intro t ht;change ¬energy t≤(1/2:ℝ);change (3/2:ℝ)≤energy t at ht;linarith
  have hbad : 1≤∫t in Gᶜ,w t ∂μ:=hcore.trans (hlow.trans
    (setIntegral_mono_set hi.integrableOn (Filter.Eventually.of_forall (fun _=>(Real.exp_pos _).le))
      (Filter.Eventually.of_forall hsub)))
  have hgood : (∫t in G,w t ∂μ)≤1 := by
    have h:=setIntegral_mono_on hi.integrableOn (integrable_const (1:ℝ)).integrableOn hG
      (f:=w) (g:=fun _=>1) (by
        intro t ht
        apply Real.exp_le_one_iff.mpr
        change energy t≤(1/2:ℝ) at ht
        have h0:=energy_nonneg t
        dsimp [w,perturbation]
        have hprod:=mul_nonneg h0 (show 0≤1-energy t by linarith only [ht])
        nlinarith only [mul_nonneg hβ hprod])
    have h' : (∫t in G,w t ∂μ)≤μ.real G := by
      simpa only [setIntegral_const,smul_eq_mul,mul_one] using h
    exact h'.trans measureReal_le_one
  have hsum:=integral_add_compl hG hi
  have he : {t | (1/2:ℝ)<energy t}=Gᶜ:=by ext t;dsimp [G];exact lt_iff_not_ge
  rw [he,gibbsLaw,measureReal_def,tilted_apply_eq_ofReal_integral' _ hG.compl,
    ENNReal.toReal_ofReal (integral_nonneg (fun _=>by positivity)),integral_div]
  change (1/2:ℝ)≤(∫t in Gᶜ,w t ∂μ)/(∫t,w t ∂μ)
  apply (le_div_iff₀ hz).mpr
  linarith only [hbad,hgood,hsum]

lemma continuous_source_lower (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {β c : ℝ} (hβ : 0≤β) (hc : 0≤c)
    (hcore : 1≤μ.real {t | (3/2:ℝ)≤energy t}*Real.exp (3*β/4)) :
    Real.exp (c*β/2)/2≤∫t,Real.exp (c*β*energy t) ∂gibbsLaw μ β := by
  let ν:=gibbsLaw μ β
  let : IsProbabilityMeasure ν:=gibbsLaw_probability μ hβ
  let B : Set ℝ:={t | (1/2:ℝ)<energy t}
  have hB : MeasurableSet B:=by dsimp [B,energy];measurability
  have hi : Integrable (fun t=>Real.exp (c*β*energy t)) ν := by
    apply (integrable_const (Real.exp (c*β*2))).mono'
      ((by fun_prop [energy] : Continuous (fun t=>Real.exp (c*β*energy t))).aestronglyMeasurable)
    apply Filter.Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (energy_le_two t) (mul_nonneg hc hβ))
  have h:=setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hB
    (f:=fun _=>Real.exp (c*β/2)) (by
      intro t ht
      apply Real.exp_le_exp.mpr
      change (1/2:ℝ)<energy t at ht
      nlinarith only [mul_nonneg (mul_nonneg hc hβ) (sub_nonneg.mpr ht.le)])
  rw [setIntegral_const,smul_eq_mul] at h
  have hm:=continuous_bad_probability μ hβ hcore
  have hl:=mul_le_mul_of_nonneg_right hm (Real.exp_pos (c*β/2)).le
  have htotal:=h.trans (setIntegral_le_integral hi (Filter.Eventually.of_forall (fun _=>(Real.exp_pos _).le)))
  change _≤∫t,Real.exp (c*β*energy t) ∂ν
  change (1/2:ℝ)*Real.exp (c*β/2)≤ν.real B*Real.exp (c*β/2) at hl
  linarith only [hl,htotal]


/-- The obstruction also holds for any fixed reference assigning positive mass
near the bad angle, including continuous references. -/
theorem exists_small_response_bad_source_of_core_mass
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hm : 0<μ.real {t | (3/2:ℝ)≤energy t})
    {c ε : ℝ} (hc : 0<c) (hε : 0<ε) (B M : ℝ) :
    ∃β : ℝ,1≤β ∧ B≤β ∧ SmallResponses c β ε (perturbation β) ∧
      M<∫t,Real.exp (c*β*energy t) ∂gibbsLaw μ β := by
  let m:=μ.real {t | (3/2:ℝ)≤energy t}
  let d:ℝ:=4*(|M|+1)/c
  have hd : 0<d:=by dsimp [d];positivity
  obtain ⟨β,hβ1,hlarge,hresp⟩:=exists_smallResponses hc hε
    (|B|+4*|Real.log m|+d+1)
  have hβ : 0<β:=lt_of_lt_of_le zero_lt_one hβ1
  have hB : B≤β:=by linarith only [hlarge,le_abs_self B,abs_nonneg (Real.log m),hd]
  have hlog : -Real.log m≤3*β/4:=by
    linarith only [hlarge,abs_nonneg B,abs_nonneg (Real.log m),neg_le_abs (Real.log m),hd]
  have hcore : 1≤m*Real.exp (3*β/4) := by
    have h:=Real.one_le_exp (show 0≤Real.log m+3*β/4 by linarith only [hlog])
    rwa [Real.exp_add,Real.exp_log hm] at h
  have hM : d≤β:=by linarith only [hlarge,abs_nonneg B,abs_nonneg (Real.log m)]
  have hM' : 4*(|M|+1)≤β*c:=(div_le_iff₀ hc).mp hM
  refine ⟨β,hβ1,hB,hresp,?_⟩
  have hs:=continuous_source_lower μ hβ.le hc.le hcore
  have hexp:=Real.add_one_le_exp (c*β/2)
  nlinarith only [hs,hexp,hM',le_abs_self M]

lemma core_mass_pos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [Measure.IsOpenPosMeasure μ] : 0<μ.real {t | (3/2:ℝ)≤energy t} := by
  let O : Set ℝ:={t | (3/2:ℝ)<energy t}
  have hO : IsOpen O:=by dsimp [O,energy];exact isOpen_lt continuous_const (by fun_prop)
  have hmem : Real.pi∈O:=by dsimp [O,energy];norm_num
  have hp : 0<μ.real O:=ENNReal.toReal_pos (hO.measure_pos μ ⟨Real.pi,hmem⟩).ne'
    (measure_ne_top μ O)
  exact hp.trans_le (measureReal_mono (by
    intro t ht
    change (3/2:ℝ)<energy t at ht
    exact ht.le))

/-- Even a reference positive on all open sets cannot turn these finite-order
log-potential bounds alone into a uniform regulator expectation. -/
theorem exists_small_response_bad_source (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [Measure.IsOpenPosMeasure μ] {c ε : ℝ} (hc : 0<c) (hε : 0<ε) (B M : ℝ) :
    ∃β : ℝ,1≤β ∧ B≤β ∧ SmallResponses c β ε (perturbation β) ∧
      M<∫t,Real.exp (c*β*energy t) ∂gibbsLaw μ β :=
  exists_small_response_bad_source_of_core_mass μ (core_mass_pos μ) hc hε B M



end Mettapedia.ProbabilityTheory.RegulatedPotentialStability
