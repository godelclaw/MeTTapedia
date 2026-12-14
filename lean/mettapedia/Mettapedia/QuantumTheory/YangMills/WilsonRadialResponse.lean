import Mettapedia.QuantumTheory.YangMills.WilsonSignedJet

/-!
# Radial response of a generated Wilson plaquette

Push the full second posterior onto the scaled plaquette action. The same
probability law represents the partition ratio and its marked numerator.
There is no field cutoff in these identities.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
open Finset MeasureTheory
open scoped Classical Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonRadialResponse
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot
open SU2WilsonAveragedBlock SU2WilsonAveragedKernel SU2WilsonAveragedFixedRoot
open SU2WilsonAveragedFiniteEnergy WilsonSignedPatch
open SU2WilsonAssembly.ScaleTwo (plaquetteAction)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open WilsonBlockElimination (normalizedLaw integral_normalizedLaw isProbabilityMeasure_normalizedLaw)
open WilsonKernelOutputResponse (Frame)

variable {n : ℕ}

def scaled (β : ℝ) (H : C(ℝ,ℝ)) : C(ℝ,ℝ) := ⟨fun y => H (β*y), by fun_prop⟩

def coordinate (β : ℝ) (p : Face n) : C(Field (doubleIndex n),ℝ) :=
  ⟨fun U => β * plaquetteAction p U, by fun_prop⟩

def conditional (β : ℝ) (V : Field n) := normalizedLaw volume (posterior β V)

lemma positive (β : ℝ) (V : Field n) : ∀ U, 0 < posterior β V U :=
  WilsonIncomingMixedResponse.posteriorWeight_pos _ _
    (coarseDensity_pos _ _ _ (wilsonDensity_pos _ β)) V

instance conditional_probability (β : ℝ) (V : Field n) :
    IsProbabilityMeasure (conditional β V) :=
  isProbabilityMeasure_normalizedLaw volume _ (positive β V)

def radial (β : ℝ) (p : Face n) (V : Field n) : Measure ℝ :=
  (conditional β V).map (coordinate β p)

instance radial_probability (β : ℝ) (p : Face n) (V : Field n) :
    IsProbabilityMeasure (radial β p V) := by
  constructor
  rw [radial,Measure.map_apply (coordinate β p).continuous.measurable MeasurableSet.univ]
  simp

theorem radial_mean (β : ℝ) (p : Face n) (V : Field n) (H : C(ℝ,ℝ)) :
    (∫ x, H x ∂radial β p V) = response β p (scaled β H) V := by
  rw [radial,integral_map (coordinate β p).continuous.aemeasurable
    H.continuous.aestronglyMeasurable]
  exact integral_normalizedLaw volume _ (positive β V) (faceTag p (scaled β H))

def factor (H : C(ℝ,ℝ)) (z : ℝ) : C(ℝ,ℝ) :=
  ⟨fun x => Real.exp (z * H x), by fun_prop⟩

/-- The parameter of the original tilt runs from one to zero during removal. -/
theorem radial_ratio (β : ℝ) (p : Face n) (V : Field n) (H : C(ℝ,ℝ)) (z : ℝ) :
    ratio β p (insertion (scaled β H) (1-z)) V =
      ∫ x, Real.exp (z * H x) ∂radial β p V := by
  have he : insertion (scaled β H) (1-z) = scaled β (factor H z - 1) := by
    ext y
    simp [insertion,scaled,factor]
  change _ = ∫ x, factor H z x ∂radial β p V
  rw [he,ratio_eq,← radial_mean,radial,
    integral_map (coordinate β p).continuous.aemeasurable
      (factor H z - 1).continuous.aestronglyMeasurable,
    integral_map (coordinate β p).continuous.aemeasurable
      (factor H z).continuous.aestronglyMeasurable]
  change 1 + (∫ U, factor H z (coordinate β p U) - 1 ∂conditional β V) =
    ∫ U, factor H z (coordinate β p U) ∂conditional β V
  rw [integral_sub (f := fun U => factor H z (coordinate β p U)) (integrable_continuous_fun (conditional β V)
    ((factor H z).continuous.comp (coordinate β p).continuous)) (integrable_const _)]
  simp

theorem integral_factor_pos (β : ℝ) (p : Face n) (V : Field n) (H : C(ℝ,ℝ)) (z : ℝ) :
    0 < ∫ x, Real.exp (z * H x) ∂radial β p V := by
  rw [← radial_ratio]
  apply ratio_pos
  intro y _ _
  simp [insertion,Real.exp_pos]

theorem radial_moving (β : ℝ) (p : Face n) (V : Field n) (H : C(ℝ,ℝ)) (z : ℝ) :
    moving β p (scaled β H) (1-z) V =
      (∫ x, H x * Real.exp (z * H x) ∂radial β p V) /
        (∫ x, Real.exp (z * H x) ∂radial β p V) := by
  have he : markedInsertion (scaled β H) (1-z) = scaled β (H * factor H z) := by
    ext y
    simp [markedInsertion,scaled,factor]
  rw [show moving β p (scaled β H) (1-z) V = _ from
    congrFun (moving_eq β p (scaled β H) (1-z)) V, quotient, he, ← radial_mean, radial_ratio]
  rfl

theorem radial_word (β : ℝ) (p : Face n) (l : Link 4 n) (w : List Frame)
    (H : C(ℝ,ℝ)) (z : ℝ) :
    ordered β l w (fun V => -Real.log (ratio β p (insertion (scaled β H) (1-z)) V)) =
    ordered β l w (fun V => -Real.log (∫ x, Real.exp (z * H x) ∂radial β p V)) := by
  simp_rw [radial_ratio]

/-- At every tilt the marginal log density is affine in the two actions.
The joint complementary interaction stays in the integrand. -/
theorem factor_split (P P₀ Q C z : ℝ) (hp : 0 < P) (h0 : 0 < P₀) :
    P * C * Real.exp (z * (-Real.log (P/P₀) - Q)) =
      P₀ * C * Real.exp ((1-z) * Real.log (P/P₀) - z * Q) := by
  rw [show (1-z) * Real.log (P/P₀) - z * Q =
    Real.log (P/P₀) + z * (-Real.log (P/P₀) - Q) by ring, Real.exp_add,
    Real.exp_log (div_pos hp h0)]
  field_simp

section Fourth

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ)

private lemma quadratic_square (h₁ : Integrable X μ)
    (h₂ : Integrable (fun x => X x ^ 2) μ) (h₃ : Integrable (fun x => X x ^ 3) μ)
    (h₄ : Integrable (fun x => X x ^ 4) μ) (a b : ℝ) :
    0 ≤ (∫ x, X x ^ 4 ∂μ) + (2*a) * (∫ x, X x ^ 3 ∂μ) +
      (a^2+2*b) * (∫ x, X x ^ 2 ∂μ) + (2*a*b) * (∫ x, X x ∂μ) + b^2 := by
  have hh : 0 ≤ ∫ x, X x ^ 4 + (2*a)*X x ^ 3 + (a^2+2*b)*X x ^ 2 +
      (2*a*b)*X x + b^2 ∂μ := by
    apply integral_nonneg
    intro x
    change 0 ≤ X x ^ 4 + _ + _ + _ + _
    linarith only [sq_nonneg (X x^2 + a*X x + b)]
  have i₃ : Integrable (fun x => X x ^ 4 + 2*a*X x ^ 3) μ :=
    h₄.add (h₃.const_mul (2*a))
  have i₂ : Integrable (fun x => X x ^ 4 + 2*a*X x ^ 3 + (a^2+2*b)*X x ^ 2) μ :=
    i₃.add (h₂.const_mul (a^2+2*b))
  have i₁ : Integrable (fun x => X x ^ 4 + 2*a*X x ^ 3 + (a^2+2*b)*X x ^ 2 +
      2*a*b*X x) μ := i₂.add (h₁.const_mul (2*a*b))
  rw [integral_add i₁ (integrable_const _),
    integral_add i₂ (h₁.const_mul _),integral_add i₃ (h₂.const_mul _),
    integral_add h₄ (h₃.const_mul _)] at hh
  simpa only [integral_const_mul,integral_const,probReal_univ,one_smul] using hh

/-- Fourth log derivative expressed in possibly uncentered scalar moments. -/
def fourthLog (m v c d : ℝ) := d - 4*m*c - 3*v^2 + 12*m^2*v - 6*m^4

/-- Any choice of origin works. In a Gaussian comparison this permits
centering at the comparison mean even though the tilted mean differs. -/
theorem abs_fourthLog_le (h₁ : Integrable X μ)
    (h₂ : Integrable (fun x => X x ^ 2) μ) (h₃ : Integrable (fun x => X x ^ 3) μ)
    (h₄ : Integrable (fun x => X x ^ 4) μ) :
    |fourthLog (∫ x, X x ∂μ) (∫ x, X x ^ 2 ∂μ)
      (∫ x, X x ^ 3 ∂μ) (∫ x, X x ^ 4 ∂μ)| ≤ 2 * ∫ x, X x ^ 4 ∂μ := by
  let m := ∫ x, X x ∂μ
  let v := ∫ x, X x ^ 2 ∂μ
  have hs := quadratic_square μ X h₁ h₂ h₃ h₄
  have hv : m^2 ≤ v := by
    have hh : 0 ≤ ∫ x, X x ^ 2 + (-2*m)*X x + m^2 ∂μ := by
      apply integral_nonneg
      intro x
      change 0 ≤ X x ^ 2 + _ + _
      linarith only [sq_nonneg (X x - m)]
    have hi : Integrable (fun x => X x ^ 2 + (-2*m)*X x) μ :=
      h₂.add (h₁.const_mul (-2*m))
    rw [integral_add hi (integrable_const _),
      integral_add h₂ (h₁.const_mul _),integral_const_mul,integral_const,
      probReal_univ,one_smul] at hh
    dsimp [v,m] at hh ⊢
    linarith
  unfold fourthLog
  have hd := hs 0 (-v)
  have hl := hs (-2*m) (2*m^2-v)
  have hu := hs (2*m) (-v-2*m^2)
  have hm := mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hv)
  have ha := sq_nonneg (2*v-3*m^2)
  have hb := sq_nonneg (m^2)
  dsimp [v,m] at hd hl hu hm ha hb
  exact abs_le.mpr ⟨by linarith only [hd,hl,hm,hb], by linarith only [hu,ha,hb]⟩

end Fourth

section Unmasked

open WilsonOrderedLie (rotateLink rotateLink_zero)
variable {β r u θ : ℝ} {V : Field n}

/-- An envelope on the whole thermal half-line, independent of the side.
The first inequality permits a signed tag with an arbitrarily large
negative part. The second pays for the denominator by Jensen. -/
structure Envelope (H : C(ℝ,ℝ)) (B : ℝ) : Prop where
  pos : 0 < B
  upper : ∀ x, 0 ≤ x → H x ≤ B
  size : ∀ x, 0 ≤ x → |H x| ≤ B * Real.exp (source 1 * x / 256)

def normalizedTag (H : C(ℝ,ℝ)) (B z : ℝ) : C(ℝ,ℝ) :=
  ⟨fun x => Real.exp (z * H x - B), by fun_prop⟩

def lowerCost (B u : ℝ) := B + B * (attenuation 1 u 0 * meanCost 1 u)

def fullCost (B r u : ℝ) :=
  let M := Real.exp (lowerCost B u)
  let C := responseCost share u 4 * price 1 r u 0
  2^3 * C * (2^3 * M * Jet.inverseCost (2^4 * M *
    (attenuation 1 u 0 * meanCost 1 u + C)) 4)

variable {H : C(ℝ,ℝ)} {B z : ℝ}

lemma scaled_omitted (hb : 0 ≤ β) {f : C(ℝ,ℝ)}
    (hf : ∀ x, 0 ≤ x → |f x| ≤ Real.exp (source 1 * x / 256)) :
    Omitted 1 β 0 (scaled β f) where
  vanish _ hy _ ht := False.elim ((not_lt.mpr (mul_nonneg hb hy)) ht)
  growth _ hy _ := hf _ (mul_nonneg hb hy)

lemma normalized_omitted (hb : 0 ≤ β) (he : Envelope H B) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    Omitted 1 β 0 (scaled β (normalizedTag H B z)) := by
  apply scaled_omitted hb
  intro x hx
  change |Real.exp (z * H x - B)| ≤ _
  rw [abs_of_pos (Real.exp_pos _)]
  exact (Real.exp_le_one_iff.mpr (sub_nonpos.mpr
    ((mul_le_mul_of_nonneg_left (he.upper x hx) hz.1).trans
      (mul_le_of_le_one_left he.pos.le hz.2)))).trans
    (Real.one_le_exp (by positivity [source_pos 1]))

lemma scaled_integral (β : ℝ) (p : Face n) (V : Field n) (f : C(ℝ,ℝ)) :
    response β p (scaled β f) V =
      ∫ U, f (coordinate β p U) ∂conditional β V := by
  rw [← radial_mean,radial,integral_map (coordinate β p).continuous.aemeasurable
    f.continuous.aestronglyMeasurable]

lemma normalized_eq (β : ℝ) (p : Face n) (V : Field n) (H : C(ℝ,ℝ)) (B z : ℝ) :
    response β p (scaled β (normalizedTag H B z)) V =
    Real.exp (-B) * ratio β p (insertion (scaled β H) (1-z)) V := by
  rw [← radial_mean,radial_ratio,← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change Real.exp (z * H x - B) = _
  dsimp only
  rw [← Real.exp_add,sub_eq_neg_add]

lemma normalized_pos (β : ℝ) (p : Face n) (H : C(ℝ,ℝ)) (B z : ℝ) (U : Field n) :
    0 < response β p (scaled β (normalizedTag H B z)) U := by
  rw [normalized_eq,radial_ratio]
  exact mul_pos (Real.exp_pos _) (integral_factor_pos _ _ _ _ _)

theorem normalized_lower (h : Regular 1 β r u θ V) (he : Envelope H B)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (p : Face n) :
    Real.exp (-lowerCost B u) ≤ response β p (scaled β (normalizedTag H B z)) V := by
  let f : C(ℝ,ℝ) := ⟨fun x => B⁻¹ * H x, by fun_prop⟩
  have hf : Omitted 1 β 0 (scaled β f) := by
    apply scaled_omitted h.beta.le
    intro x hx
    change |B⁻¹ * H x| ≤ _
    rw [abs_mul,abs_of_pos (inv_pos.mpr he.pos),inv_mul_le_iff₀ he.pos]
    exact he.size x hx
  have ht := response_le h p hf
  rw [scaled_integral] at ht
  change |∫ U, B⁻¹ * H (coordinate β p U) ∂conditional β V| ≤ _ at ht
  rw [integral_const_mul,abs_mul,abs_of_pos (inv_pos.mpr he.pos),
    inv_mul_le_iff₀ he.pos] at ht
  let L : C(Field (doubleIndex n),ℝ) :=
    ⟨fun U => z * H (coordinate β p U) - B, by fun_prop⟩
  have hj : Real.exp (∫ U, L U ∂conditional β V) ≤
      ∫ U, Real.exp (L U) ∂conditional β V :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall (fun _ => Set.mem_univ _))
      (integrable_continuous_fun _ L.continuous)
      (integrable_continuous_fun _ (Real.continuous_exp.comp L.continuous))
  rw [scaled_integral]
  refine le_trans (Real.exp_le_exp.mpr ?_) hj
  simp only [L,ContinuousMap.coe_mk]
  rw [integral_sub (integrable_continuous_fun _ (by fun_prop)) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul]
  have hs := mul_le_mul_of_nonneg_left (abs_le.mp ht).1 hz.1
  have hb := mul_le_of_le_one_left ((abs_nonneg _).trans ht) hz.2
  unfold lowerCost
  linarith only [hs,hb]

/-- Every input value participates. The spatial factor persists through
both normalizations and all contacts through order four. -/
theorem unmasked_jet (h : Regular 1 β r u θ V) (hβ : 1 ≤ β)
    (he : Envelope H B) (hz : z ∈ Set.Icc (0:ℝ) 1) (p : Face n) (l : Link 4 n) :
    Jet β l V 4 (logContrast β V p (insertion (scaled β H) (1-z)))
      (fullCost B r u * Real.exp (-rate 1 * dist (anchor p) l)) := by
  let f := scaled β (normalizedTag H B z)
  let g := insertion (scaled β H) (1-z)
  let M := Real.exp (lowerCost B u)
  let E := Real.exp (-rate 1 * dist (anchor p) l)
  let C := responseCost share u 4 * price 1 r u 0
  have hc : 0 ≤ C := mul_nonneg (responseCost_nonneg share_pos u 4) (price_pos _ _ _ _).le
  have hm : 0 < M := Real.exp_pos _
  have hom : Omitted 1 β 0 f := normalized_omitted h.beta.le he hz
  have ht : Jet β l V 4 (contrast β V p f) (C * E) := by
    simpa only [C,E,mul_assoc] using contrast_jet h hβ share_pos share_le p hom l
  have hr : Jet β l V 4 (response β p f) (attenuation 1 u 0 * meanCost 1 u + C) := by
    have hh : ⇑(response β p f) = (fun _ => response β p f V) + contrast β V p f := by
      funext U
      rw [Pi.add_apply,contrast]
      ring
    rw [hh]
    have hed : E ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (rate_pos 1).le) dist_nonneg)
    exact (Jet.const β l V 4 (response_le h p hom)).add
      (ht.mono (mul_le_of_le_one_right hc hed))
  have hi := (Jet.const β l V 4 (abs_of_pos hm).le).mul hr
  have hp (U : Field n) : 0 < ((fun _ : Field n => M) * ⇑(response β p f)) U :=
    mul_pos hm (normalized_pos _ _ _ _ _ _)
  have hlo : 1/2 ≤ ((fun _ : Field n => M) * ⇑(response β p f)) V := by
    refine le_trans (show (1:ℝ)/2 ≤ 1 by norm_num) ?_
    change 1 ≤ M * response β p f V
    apply le_trans _ (mul_le_mul_of_nonneg_left (normalized_lower h he hz p) hm.le)
    rw [Real.exp_neg,show Real.exp (lowerCost B u) = M from rfl,mul_inv_cancel₀ hm.ne']
  have hinv := (Jet.const β l V 3 (abs_of_pos hm).le).mul (hi.inv hp hlo).lower
  have hpos := normalized_pos β p H B z
  have eq (U : Field n) : logChange β p g U = -Real.log (response β p f U) - B := by
    unfold f g logChange
    rw [normalized_eq,radial_ratio,Real.log_mul (Real.exp_pos _).ne'
      (integral_factor_pos _ _ _ _ _).ne',Real.log_exp]
    ring
  refine ⟨?_,fun a => ?_⟩
  · rw [logContrast,sub_self,abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc) hinv.nonneg) (Real.exp_nonneg _)
  obtain ⟨F,hF,hj⟩ := ht.2 a
  refine ⟨-(F * ((fun _ : Field n => M) * ((fun _ : Field n => M) * ⇑(response β p f))⁻¹)), fun U => ?_,
    (hj.mul hinv).neg.mono (le_of_eq ?_)⟩
  · have hd : HasDerivAt (fun t => response β p f (rotateLink l a t U)) (Real.sqrt β * F U) 0 := by
      apply ((hF U).add_const (response β p f V)).congr_of_eventuallyEq
      exact Filter.Eventually.of_forall fun t => by simp [contrast]
    have hl := (((hd.log (by simpa only [rotateLink_zero] using
      (hpos U).ne')).neg.sub_const B).sub_const (logChange β p g V))
    change HasDerivAt (fun t => logContrast β V p g (rotateLink l a t U)) _ 0
    simp only [logContrast,eq,Pi.neg_apply,Pi.mul_apply,Pi.inv_apply]
    rw [eq V] at hl
    apply hl.congr_deriv
    simp only [rotateLink_zero]
    have hp' : 0 < response β p f U := hpos U
    field_simp
  · unfold fullCost
    simp only [M,C,E]
    ring

end Unmasked
section Smoothing
/-- Uniform radial comparison after taking the thermal limit. Here
`l,u` bracket the Gaussian precisions and `e` is the tapered contribution
of degrees two through four. -/
theorem radial_sandwich {x l u a d e : ℝ} (hx : 0 ≤ x)
    (hl : 63/100 ≤ l) (hu : u ≤ 1) (hd : l ≤ d) (hd' : d ≤ u)
    (ha : l*x ≤ a) (ha' : a ≤ u*x) (he : |e| ≤ 1/1000) :
    let H := a - 4*x + (4-d)*x/(1+x^6) - e;
    -(4-l)*x - 1/1000 ≤ H ∧ H ≤ -(4-u)*x + 29/10 := by
  intro H
  have ht : 0 ≤ (4-d)*x/(1+x^6) := by
    have : 0 ≤ 4-d := by linarith
    positivity
  have hg : x/(1+x^6) ≤ 6/7 := by
    rw [div_le_iff₀ (by positivity : 0 < 1+x^6)]
    by_cases h : x ≤ 6/7
    · linarith only [h,show 0 ≤ x^6 by positivity]
    have hq : 0 ≤ (x-1)^2 * (x^4+2*x^3+3*x^2+4*x+5) := by positivity
    linarith only [hq,lt_of_not_ge h]
  have hr := mul_le_mul (show 4-d ≤ 337/100 by linarith) hg (by positivity) (by norm_num)
  rw [← mul_div_assoc] at hr
  unfold H
  constructor
  · linarith only [ha,ht,(abs_le.mp he).2]
  · linarith only [ha',hr,(abs_le.mp he).1]

/-- Comparison with a shifted Gaussian of variance at most 5/17.
Only its centered fourth moment is used. X is centered at that
Gaussian mean in both measures. -/
theorem dominated_fourthLog {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hd : μ ≤ (22 : ENNReal) • ν)
    (h₁ : Integrable X μ) (h₂ : Integrable (fun x => X x ^ 2) μ)
    (h₃ : Integrable (fun x => X x ^ 3) μ)
    (h₄ : Integrable (fun x => X x ^ 4) ν)
    (hG : (∫ x, X x ^ 4 ∂ν) ≤ 3 * (5/17)^2) :
    |fourthLog (∫ x, X x ∂μ) (∫ x, X x ^ 2 ∂μ)
      (∫ x, X x ^ 3 ∂μ) (∫ x, X x ^ 4 ∂μ)| ≤ 12 := by
  have he : μ ≤ (22 : ENNReal) • ν := hd
  have hi := h₄.smul_measure (by simp : (22 : ENNReal) ≠ ⊤)
  have hc := integral_mono_measure he
    (Filter.Eventually.of_forall (fun x => by change 0 ≤ X x ^ 4; positivity)) hi
  rw [integral_smul_measure] at hc
  norm_num at hc
  exact (abs_fourthLog_le μ X h₁ h₂ h₃ (hi.mono_measure he)).trans (by linarith only [hc,hG])


/-- The profile that the completion contributes for a linear thermal
action with a unit mismatch of slopes. -/
def shoulder (r : ℝ) := r^14 / (2 * (64 + r^12))

theorem shoulder_eq (r : ℝ) :
    shoulder r = (r^2/2)^7 / (1 + (r^2/2)^6) := by
  unfold shoulder
  field_simp
  ring

private def f₁ (r : ℝ) := r^13 * (r^12 + 448) / (64 + r^12)^2
private def f₂ (r : ℝ) := r^12 * (r^24 - 3328*r^12 + 372736) / (64 + r^12)^3
private def f₃ (r : ℝ) :=
  768*r^11 * (55*r^24 - 18304*r^12 + 372736) / (64 + r^12)^4
private def f₄ (r : ℝ) :=
  -768*r^10 * (715*r^36 - 580800*r^24 + 40734720*r^12 - 262406144) / (64 + r^12)^5

private lemma first : deriv shoulder = f₁ := by
  funext r
  have h := hasDerivAt_id' r
  have hd := (h.pow 14).div (((h.pow 12).const_add 64).const_mul 2) (by simp only [Pi.pow_apply]; positivity)
  refine hd.deriv.trans ?_
  simp only [Pi.pow_apply]
  unfold f₁
  field_simp
  ring

private lemma second : deriv f₁ = f₂ := by
  funext r
  have h := hasDerivAt_id' r
  have hd := ((h.pow 13).mul ((h.pow 12).add_const 448)).div
    (((h.pow 12).const_add 64).pow 2) (by simp only [Pi.pow_apply]; positivity)
  refine hd.deriv.trans ?_
  simp only [Pi.pow_apply,Pi.mul_apply]
  unfold f₂
  field_simp
  ring

private lemma third : deriv f₂ = f₃ := by
  funext r
  have h := hasDerivAt_id' r
  have hd := ((h.pow 12).mul (((h.pow 24).sub
    ((h.pow 12).const_mul 3328)).add_const 372736)).div
    (((h.pow 12).const_add 64).pow 3) (by simp only [Pi.pow_apply]; positivity)
  refine hd.deriv.trans ?_
  simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply]
  unfold f₃
  field_simp
  ring

private lemma fourth : deriv f₃ = f₄ := by
  funext r
  have h := hasDerivAt_id' r
  have hd := (((h.pow 11).const_mul 768).mul ((((h.pow 24).const_mul 55).sub
    ((h.pow 12).const_mul 18304)).add_const 372736)).div
    (((h.pow 12).const_add 64).pow 4) (by simp only [Pi.pow_apply]; positivity)
  refine hd.deriv.trans ?_
  simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply]
  unfold f₄
  field_simp
  ring

theorem shoulder_fourth :
    deriv (deriv (deriv (deriv shoulder))) (13/10) ∈ Set.Ioo (-795 : ℝ) (-794) := by
  rw [first,second,third,fourth]
  norm_num [Set.mem_Ioo,f₄]

/-- Price a six-face input using one frame at one fixed thermal angle.
The error is measured in the fourth derivative itself. -/
theorem six_face_floor {s R E : ℝ} (hs : 3 ≤ s) (hE : |E| ≤ 80)
    (hR : 6 * 2^4 * |E - s * deriv (deriv (deriv (deriv shoulder))) (13/10)| ≤ R) :
    220000 ≤ R := by
  refine le_trans ?_ hR
  have hn := mul_le_mul_of_nonneg_left shoulder_fourth.2.le (by linarith : 0 ≤ s)
  linarith only [hs,hn,(abs_le.mp hE).1,
    le_abs_self (E - s * deriv (deriv (deriv (deriv shoulder))) (13/10))]

/-- Summation after thermal smoothing. Each individual leverage uses the
same conditional variance as the fourth cumulant comparison. -/
theorem smoothed_row {ι : Type*} (P : Finset ι) (w b v k : ι → ℝ)
    (hw : ∀ i ∈ P, 0 ≤ w i) (hv : ∀ i ∈ P, 4/5 ≤ v i)
    (hb : ∀ i ∈ P, b i ^ 2 ≤ 4 * v i)
    (he : ∑ i ∈ P, w i * b i ^ 2 ≤ 21) (hk : ∀ i ∈ P, |k i| ≤ 12) :
    ∑ i ∈ P, w i * (32 * (b i ^ 2 / v i)^2 * |k i|) ≤ 40320 := by
  calc
    _ ≤ ∑ i ∈ P, (1920:ℝ) * (w i * b i ^ 2) := by
      refine sum_le_sum fun i hi => ?_
      have hv' : 0 < v i := by linarith only [hv i hi]
      have hq : b i ^ 2 / v i ≤ 4 := (div_le_iff₀ hv').mpr (hb i hi)
      have hr : b i ^ 2 / v i ≤ 5/4 * b i ^ 2 := by
        rw [div_le_iff₀ hv']
        nlinarith only [mul_le_mul_of_nonneg_left (hv i hi) (sq_nonneg (b i))]
      have hs := mul_le_mul hq hr (by positivity) (by norm_num)
      rw [mul_left_comm (1920:ℝ)]
      apply mul_le_mul_of_nonneg_left _ (hw i hi)
      have h := mul_le_mul_of_nonneg_left (hk i hi)
        (by positivity : 0 ≤ 32 * (b i ^ 2 / v i)^2)
      linarith only [hs,h]
    _ ≤ _ := by rw [← mul_sum]; linarith only [he]

end Smoothing
section Pair

open SU2WilsonAveragedRootedHistory WilsonReplicaExterior WilsonReplicaChart WilsonReplicaPaths
open WilsonHistoryCollarConcentration
open WilsonBlockElimination (expectation)
variable {β r u θ : ℝ} {V : Field n}

/-- Joint partition ratio divided by the product of the two single
ratios. Constants multiplying either mark cancel. -/
def interactionRatio (β : ℝ) (p q : Face n) (f g : C(ℝ,ℝ)) (V : Field n) : ℝ :=
  expectation volume (posterior β V) (faceTag p f * faceTag q g) /
    (response β p f V * response β q g V)

lemma interactionRatio_eq (β : ℝ) (p q : Face n) (f g : C(ℝ,ℝ)) (V : Field n) :
    let W := coupledDensity (doubleIndex n) 4 β
    let Z := fun G => coarseDensity n (4*β) G V
    interactionRatio β p q f g V =
    (Z (W * (faceTag p f * faceTag q g)) / Z W) /
      ((Z (W * faceTag p f) / Z W) * (Z (W * faceTag q g) / Z W)) := by
  intro W Z
  have he (A : C(Field (doubleIndex n),ℝ)) :
      expectation volume (posterior β V) A = Z (W*A) / Z W := by
    apply congrArg (· / Z W)
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro U
    change W U * density n (4*β) (V,U) * A U = W U * A U * density n (4*β) (V,U)
    ring
  exact congrArg₂ (· / ·) (he _) (congrArg₂ (· * ·) (he (faceTag p f)) (he (faceTag q g)))

lemma face_pair (h : Regular 1 β r u θ V) (p q : Face n)
    (f g : C(ℝ,ℝ)) (hf : ∀ x, 0 ≤ x → x ≤ 2 → |f x| ≤ 1)
    (hg : ∀ x, 0 ≤ x → x ≤ 2 → |g x| ≤ 1) :
    |expectation volume (posterior β V) (faceTag p f * faceTag q g) -
      response β p f V * response β q g V| ≤
      prefactor 1 r u * Real.exp (-rate 1 * dist (anchor p) (anchor q)) := by
  let P : Finset (NoiseIndex n 1) := ∅
  let ξ : NoiseConfig n 1 := 1
  let F (a : Face n) (b : C(ℝ,ℝ)) := (faceTag a b).comp (current 1 V)
  have hm (a : Face n) (b : C(ℝ,ℝ)) (hb : ∀ x, 0 ≤ x → x ≤ 2 → |b x| ≤ 1) :
      (∫ x, (F a b x)^4 ∂pinnedLaw n 1 β 4 V P ξ) ≤ 1 := by
    simp only [P,pinnedLaw_empty]
    refine le_trans (integral_mono (integrable_continuous_fun _
      ((F a b).continuous.pow 4)) (integrable_const (1:ℝ)) (fun w => ?_)) (by simp)
    change F a b w ^ 4 ≤ 1
    rw [← Even.pow_abs (by decide : Even 4)]
    apply pow_le_one₀ (abs_nonneg _)
    change |b (plaquetteAction a (current 1 V w))| ≤ 1
    rw [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
    have hy := SU2WilsonBlockIntegration.potential_bounds
      (holonomy (fun i => current 1 V w (linkAt a i)))
    exact hb _ hy.1 hy.2
  have ht := abs_covariance_curved_pinnedLaw_of_fourthMoment 1
    (by norm_num : (0:ℝ) < 4) (by norm_num) h.radius h.chart h.budget (le_refl 0)
    h.thermal h.connection V h.nonneg h.small h.field h.price P ξ (by simp [P]) (by simp [P])
    (anchor p) (anchor q) (F p f) (F q g)
    (fun x y e => congrArg f (local_action p V x y e))
    (fun x y e => congrArg g (local_action q V x y e)) zero_le_one (hm p f hf) (hm q g hg)
  simp only [P,pinnedLaw_empty] at ht
  change |WilsonBlockElimination.covariance volume (posterior β V)
    (faceTag p f) (faceTag q g)| ≤ _
  rw [covariance_rooted β V _ _ (face_gauge p f) (face_gauge q g)]
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
  unfold prefactor
  exact add_le_add (le_abs_self _) (by
    gcongr
    exact Real.one_le_exp (by unfold entropy; positivity))

/-- The first genuinely simultaneous correction, before taking the log.
Both insertions may run over their entire tilt intervals. -/
theorem simultaneous {H K : C(ℝ,ℝ)} {B z t : ℝ}
    (h : Regular 1 β r u θ V) (he : Envelope H B) (hk : Envelope K B)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (p q : Face n) :
    |interactionRatio β p q (scaled β (normalizedTag H B z))
      (scaled β (normalizedTag K B t)) V - 1| ≤
      (prefactor 1 r u / Real.exp (-lowerCost B u)^2) *
        Real.exp (-rate 1 * dist (anchor p) (anchor q)) := by
  have aux {G : C(ℝ,ℝ)} {a : ℝ} (hG : Envelope G B) (ha : a ∈ Set.Icc (0:ℝ) 1)
      (x : ℝ) (hx : 0 ≤ x) (_ : x ≤ 2) : |scaled β (normalizedTag G B a) x| ≤ 1 := by
    change |Real.exp (a * G (β*x) - B)| ≤ _
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_left
      (hG.upper _ (mul_nonneg h.beta.le hx)) ha.1).trans
      (mul_le_of_le_one_left hG.pos.le ha.2))
  have hd := mul_le_mul (normalized_lower h he hz p) (normalized_lower h hk ht q)
    (Real.exp_nonneg _) (normalized_pos _ _ _ _ _ _).le
  rw [← sq] at hd
  have hp := lt_of_lt_of_le (by positivity) hd
  rw [interactionRatio, div_sub_one hp.ne',abs_div,abs_of_pos hp,div_mul_eq_mul_div]
  exact div_le_div₀ (mul_nonneg (prefactor_pos _ _ _).le (Real.exp_nonneg _))
    (face_pair h p q _ _ (aux he hz) (aux hk ht)) (by positivity) hd

end Pair
section Transfer

variable {β r u θ B z : ℝ} {U V : Field n} {H : C(ℝ,ℝ)}

/-- Both radii are two in thermal units. This bound gives spatial
summability without any limit in the coupling or in the side length. -/
theorem unmasked_charge (h : Regular 1 β r u θ V) (hu : Regular 1 β r u θ U)
    (hβ : 1 ≤ β) (he : Envelope H B) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (p : Face n) (l : Link 4 n) (a : Frame) {s t : List Frame}
    (hs : s.length = 3) (ht : t.length = 4) :
    charge β 2 1 l p (logChange β p (insertion (scaled β H) (1-z))) a U V s t ≤
      48 * fullCost B r u * Real.exp (-(rate 1/2) * dist (anchor p) l) := by
  let G := logChange β p (insertion (scaled β H) (1-z))
  have h₀ := unmasked_jet h.flat hβ he hz p l
  have h₃ := completed_le hβ l U a G (unmasked_jet hu hβ he hz p l) h₀ s
    (by omega) (by omega)
  have h₄ := completed_le hβ l V a G (unmasked_jet h hβ he hz p l) h₀ t
    (by omega) (by omega)
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 2^3))
    (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 2^4)))
    (by positivity : 0 ≤ 1 * Real.exp (rate 1/2 * dist (anchor p) l))).trans_eq ?_
  rw [show -(rate 1/2) * dist (anchor p) l =
    rate 1/2 * dist (anchor p) l + -rate 1 * dist (anchor p) l by ring,Real.exp_add]
  ring

/-- A finite-radius comparison suffices. Outside the radius only the
unmasked spatial estimate is used. Neither the radius nor the tolerated
local error depends on the number of input plaquettes. -/
theorem contract_of_local_comparison (l : Link 4 n) (charge w b v k : Face n → ℝ)
    {A D ε I : ℝ} (hI : 200000 ≤ I) (hA : 0 ≤ A) (hε : 0 ≤ ε)
    (hbudget : (ε * Real.exp (rate 1/4 * D) + A * Real.exp (-(rate 1/4)*D)) *
      (256 * exponentialVolumeBound 4 (rate 1/4)) ≤ 9000)
    (hdecay : ∀ p, charge p ≤ A * Real.exp (-(rate 1/2) * dist (anchor p) l))
    (hw : ∀ p, 0 ≤ w p) (hv : ∀ p, 4/5 ≤ v p)
    (hb : ∀ p, b p ^ 2 ≤ 4 * v p)
    (he : ∑ p, w p * b p ^ 2 ≤ 21) (hk : ∀ p, |k p| ≤ 12)
    (hnear : ∀ p, dist (anchor p) l ≤ D →
      charge p ≤ w p * (32 * (b p ^ 2 / v p)^2 * |k p|) + ε) :
    (∑ p, charge p) ≤ I/4 ∧ (∑ p, charge p) < 139/512 * I := by
  let C := ε * Real.exp (rate 1/4 * D) + A * Real.exp (-(rate 1/4)*D)
  have hc : 0 ≤ C := by unfold C; positivity
  have hr : 0 < rate 1 / 4 := by positivity [rate_pos 1]
  have hpoint (p : Face n) : charge p ≤ w p * (32 * (b p ^ 2 / v p)^2 * |k p|) +
      C * Real.exp (-(rate 1/4) * dist (anchor p) l) := by
    let d := dist (anchor p) l
    by_cases h : d ≤ D
    · refine (hnear p h).trans (add_le_add le_rfl ?_)
      have ht : ε ≤ (ε * Real.exp (rate 1/4 * D)) * Real.exp (-(rate 1/4)*d) := by
        rw [mul_assoc, ← Real.exp_add]
        exact le_mul_of_one_le_right hε (Real.one_le_exp (by nlinarith only [h,hr]))
      exact ht.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (Real.exp_nonneg _))
    · refine (hdecay p).trans (le_add_of_nonneg_of_le (by positivity [hw p]) ?_)
      have ht : A * Real.exp (-(rate 1/2)*d) ≤
          A * Real.exp (-(rate 1/4)*D) * Real.exp (-(rate 1/4)*d) := by
        rw [mul_assoc, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by nlinarith only [lt_of_not_ge h,hr])) hA
      exact ht.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (Real.exp_nonneg _))
  have hrow := sum_le_sum (s := univ) (fun p _ => hpoint p)
  rw [sum_add_distrib,← mul_sum] at hrow
  have hs := smoothed_row univ w b v k (fun p _ => hw p) (fun p _ => hv p)
    (fun p _ => hb p) he (fun p _ => hk p)
  have hf := (mul_le_mul_of_nonneg_left (sum_face_le l hr) hc).trans hbudget
  constructor <;> linarith only [hrow,hs,hf,hI]

end Transfer
end Mettapedia.QuantumTheory.YangMills.WilsonRadialResponse
