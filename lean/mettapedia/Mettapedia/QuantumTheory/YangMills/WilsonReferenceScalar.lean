import Mettapedia.ProbabilityTheory.SelectedQuadraticSources
import Mettapedia.QuantumTheory.YangMills.WilsonGeneratedSourceEntry

/-!
# Scalar part of the complete Wilson kinetic reference

The real part of a based plaquette chord is minus its Wilson potential.
Conjugation therefore removes every connector from the scalar row, including
all integer windings. The full reference splits exactly into its transported
vector part and this scalar part. The scalar tail and every clipped/tail
cross term remain explicit.

Selected Wilson source bounds give a volume-uniform inverse-beta exponential
price for the clipped scalar interaction. This is instantiated under the
actual full first Wilson marginal, with no regular-domain conditioning.
The local scalar mark is clipped for this value estimate; no derivative
of that cutoff is asserted. The cutoff is sigma/(8 energyUpper), and the price is
C = 64 energyUpper (H+1)^2 / sigma^2, at beta >= C/16.
At beta >= C/8 the same interaction can be inserted alongside the existing
raw winding-energy source, with price H card(T)/2 + C card(S)/beta.
Constants precede volume, reference index and selected anchors. The
reference index does not count nonlinear integrations.

This estimates an explicit regular reference compensator, not the full
actual collar/completed-reference quotient. Its uncut tail, interface terms,
fixed-retained conditional payment, source-induced minima, generated-law
induction and signed curvature reserve remain separate obligations.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Finset MeasureTheory
open scoped Classical Quaternion Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonReferenceScalar
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonBlockIntegration SU2WilsonAveragedBlock SU2WilsonAveragedPaths
open WilsonKineticReference WilsonKineticResponse WilsonKineticWinding
open WilsonKineticSources SU2WilsonAssembly.ScaleTwo WilsonGeneratedSourceEntry
open StrongCouplingTwist WilsonBlockElimination

lemma chord_re (u : SU2) : (WilsonKineticCompletion.chord u).re= -potential u := by
  rw [WilsonKineticCompletion.chord,Quaternion.re_sub,Quaternion.re_one,
    Thermal.potential_eq,scalar_eq_quaternion_re]
  ring

lemma based_chord_re {n : ℕ} (U : Field n) (x : Site 4 n) (p : Plaquette 4 n) :
    (WilsonKineticCompletion.chord (basedPlaquette U x p)).re= -plaquetteAction p U := by
  rw [chord_re,SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
  unfold basedPlaquette
  exact congrArg Neg.neg ((specialUnitaryWilsonPotential (Fin 2)).conjugation_invariant _ _)

lemma integer_chord_re {n : ℕ} (U : Field n) (p : Plaquette 4 n) (k : Fin 4→ℤ) :
    (WilsonKineticCompletion.chord (integerBased U p k)).re=
      -plaquetteAction (p.1+residue n k,p.2) U := by
  rw [chord_re,SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
  unfold integerBased
  exact congrArg Neg.neg ((specialUnitaryWilsonPotential (Fin 2)).conjugation_invariant _ _)

private def realProjection : ℍ→ₗ[ℝ]ℝ where
  toFun q:=q.re
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

/-- Winding affects the transported vector part, but never the scalar row. -/
theorem integerRow_re {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) :
    (integerRow j U p b).re=(row j U p b).re := by
  have hi:=(summable_integerRow j U p b).hasSum.map
    realProjection.toAddMonoidHom Quaternion.continuous_re
  have hs:=(hasSum_shortRow j U p b).map
    realProjection.toAddMonoidHom Quaternion.continuous_re
  apply hi.unique
  apply hs.congr_fun
  intro k
  change realCoefficient j p.2.1.1 p.2.1.2 b k *
    (WilsonKineticCompletion.chord (integerBased U p k)).re=
    realCoefficient j p.2.1.1 p.2.1.2 b k *
    (WilsonKineticCompletion.chord (shortBased U p k)).re
  rw [show shortBased U p k=basedPlaquette U p.1 (p.1+residue n k,p.2) from rfl,
    based_chord_re,integer_chord_re]

def scalarTerm {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) : ℝ :=
  (1/2:ℝ)*((row j U p false).re^2+(row j U p true).re^2)

def vectorTerm {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) : ℝ :=
  wilsonReserve*plaquetteAction p U+
    (1/2:ℝ)*(‖(integerRow j U p false).im‖^2+‖(integerRow j U p true).im‖^2)

lemma norm_sq_scalar_vector (q : ℍ) : ‖q‖^2=q.re^2+‖q.im‖^2 := by
  have hq:=Quaternion.normSq_eq_norm_mul_self q
  have hi:=Quaternion.normSq_eq_norm_mul_self q.im
  rw [Quaternion.normSq_def'] at hq hi
  change 0^2+q.imI^2+q.imJ^2+q.imK^2=‖q.im‖*‖q.im‖ at hi
  nlinarith only [hq,hi]

/-- Exact split of the UNCHANGED full integer-winding reference. -/
theorem integerEnergyTerm_split {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) :
    integerEnergyTerm j U p=vectorTerm j U p+scalarTerm j U p := by
  rw [integerEnergyTerm,norm_sq_scalar_vector (integerRow j U p false),
    norm_sq_scalar_vector (integerRow j U p true),integerRow_re,integerRow_re]
  unfold vectorTerm scalarTerm
  rw [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
  ring

theorem integerEnergy_split {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) (U : Field n) :
    integerEnergy j T U=(∑p∈T,vectorTerm j U p)+(∑p∈T,scalarTerm j U p) := by
  simp only [integerEnergy,integerEnergyTerm_split,sum_add_distrib]

/-- The cutoff acts on local scalar curvature, not on the integration domain. -/
def clippedAction {n : ℕ} (δ : ℝ) (p : Plaquette 4 n) (U : Field n) : ℝ :=
  min (plaquetteAction p U) δ

def scalarRow {n : ℕ} (j : ℕ) (f : Plaquette 4 n→ℝ) (p : Plaquette 4 n) (b : Bool) : ℝ :=
  ∑y : Site 4 n,(if b then (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).im
    else (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).re)*f (y,p.2)

def scalarEnergy {n : ℕ} (j : ℕ) (f : Plaquette 4 n→ℝ) (T : Finset (Plaquette 4 n)) : ℝ :=
  ∑p∈T,(1/2:ℝ)*((scalarRow j f p false)^2+(scalarRow j f p true)^2)

def clippedScalar {n : ℕ} (j : ℕ) (δ : ℝ) (T : Finset (Plaquette 4 n)) (U : Field n) : ℝ :=
  scalarEnergy j (fun q=>clippedAction δ q U) T

lemma scalarRow_action {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) :
    scalarRow j (fun q=>plaquetteAction q U) p b= -(row j U p b).re := by
  unfold scalarRow row
  change _= -(realProjection (∑y : Site 4 n,
    (if b then (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).im else (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).re) • WilsonKineticCompletion.chord (basedPlaquette U p.1 (y,p.2))))
  rw [map_sum]
  change _= -(∑y : Site 4 n,(if b then (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).im else (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).re)*
    (WilsonKineticCompletion.chord (basedPlaquette U p.1 (y,p.2))).re)
  simp_rw [based_chord_re,mul_neg]
  rw [sum_neg_distrib,neg_neg]

lemma clippedScalar_eq {n : ℕ} (j : ℕ) (δ : ℝ) (T : Finset (Plaquette 4 n)) (U : Field n)
    (hU : ∀p,plaquetteAction p U≤δ) :
    clippedScalar j δ T U=∑p∈T,scalarTerm j U p := by
  simp only [clippedScalar,scalarEnergy,clippedAction,min_eq_left (hU _),scalarRow_action,neg_sq,scalarTerm]

lemma scalarRow_sq_le {n : ℕ} (j : ℕ) (f : Plaquette 4 n→ℝ) (p : Plaquette 4 n) (b : Bool) :
    (scalarRow j f p b)^2≤kernelBudget*∑y : Site 4 n,
      ‖factorKernel n j p.2.1.1 p.2.1.2 p.1 y‖*(f (y,p.2))^2 := by
  let w:=fun y : Site 4 n=>‖factorKernel n j p.2.1.1 p.2.1.2 p.1 y‖
  let c:=fun y : Site 4 n=>if b then (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).im
    else (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).re
  have hc (y : Site 4 n) : |c y|≤w y := by
    dsimp only [c,w];split_ifs
    · exact Complex.abs_im_le_norm _
    · exact Complex.abs_re_le_norm _
  have hs:=sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (Site 4 n))
    (f:=w) (g:=fun y=>w y*(f (y,p.2))^2) (r:=fun y=>c y*f (y,p.2))
    (fun _ _=>norm_nonneg _) (fun _ _=>by dsimp only [w];positivity)
    (fun y _=>by
      have hh:=(sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (hc y)
      rw [sq_abs] at hh
      have hz:=mul_le_mul_of_nonneg_right hh (sq_nonneg (f (y,p.2)))
      nlinarith only [hz])
  exact hs.trans (mul_le_mul_of_nonneg_right (factorKernel_row_le _ _ _ _ _)
    (sum_nonneg (fun _ _=>by dsimp only [w];positivity)))

lemma clippedScalar_load {n : ℕ} (j : ℕ) (δ : ℝ) (T : Finset (Plaquette 4 n)) (U : Field n) :
    clippedScalar j δ T U≤kernelBudget*∑q : Plaquette 4 n,
      kernelLoad j T q*(clippedAction δ q U)^2 := by
  rw [kernelLoad_sum_mul]
  unfold clippedScalar scalarEnergy
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  have h0:=scalarRow_sq_le j (fun q=>clippedAction δ q U) p false
  have h1:=scalarRow_sq_le j (fun q=>clippedAction δ q U) p true
  nlinarith only [h0,h1]

lemma clippedAction_gauge {n : ℕ} (δ : ℝ) (p : Plaquette 4 n)
    (g : Site 4 n→SU2) (U : Field n) :
    clippedAction δ p (gaugeAct g U)=clippedAction δ p U := by
  simp only [clippedAction,plaquetteAction_gauge]

lemma clippedScalar_gauge {n : ℕ} (j : ℕ) (δ : ℝ) (T : Finset (Plaquette 4 n))
    (g : Site 4 n→SU2) (U : Field n) :
    clippedScalar j δ T (gaugeAct g U)=clippedScalar j δ T U := by
  simp only [clippedScalar,scalarEnergy,scalarRow,clippedAction_gauge]

lemma clippedAction_bounds {n : ℕ} {δ : ℝ} (hδ : 0≤δ) (p : Plaquette 4 n) (U : Field n) :
    0≤clippedAction δ p U ∧ clippedAction δ p U≤δ := by
  have hp : 0≤plaquetteAction p U:=by
    rw [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
    exact (potential_bounds _).1
  exact ⟨le_min hp hδ,min_le_right _ _⟩

lemma clippedScalar_sourceLoad {n : ℕ} (j : ℕ) (δ : ℝ) (T : Finset (Plaquette 4 n)) (U : Field n) :
    clippedScalar j δ T U≤∑q : Plaquette 4 n,sourceLoad j T q*(clippedAction δ q U)^2 := by
  apply (clippedScalar_load j δ T U).trans
  rw [mul_sum]
  apply sum_le_sum
  intro q _
  have hz : 0≤(if q∈T then wilsonReserve else 0):=by split_ifs <;> positivity [wilsonReserve_pos]
  dsimp only [sourceLoad]
  nlinarith only [mul_nonneg hz (sq_nonneg (clippedAction δ q U))]

/-- The clipped scalar reference compensator has an inverse-beta exponential
price under the SAME current law that supplies selected Wilson sources. -/
theorem clipped_scalar_source_of_wilson_sources (n j : ℕ) (μ : Measure (Field n))
    [IsProbabilityMeasure μ] {β σ H δ : ℝ} (hβ : 0<β) (hσ : 0<σ) (hH : 0≤H)
    (hδ0 : 0≤δ) (hδ : 4*energyUpper*δ≤σ)
    (hthermal : 4*energyUpper*(H+1)^2≤σ^2*β)
    (hsource : ∀T : Finset (Plaquette 4 n),
      (∫U,Real.exp (σ*β*(∑p∈T,plaquetteAction p U)) ∂μ)≤Real.exp (H*(T.card:ℝ)))
    (T : Finset (Plaquette 4 n)) :
    (∫U,Real.exp (β*clippedScalar j δ T U) ∂μ)≤
      Real.exp ((64*energyUpper*(H+1)^2/(σ^2*β))*(T.card:ℝ)) := by
  let f : Plaquette 4 n→Field n→ℝ:=fun p U=>clippedAction δ p U
  let G:=64*energyUpper*(H+1)^2/(σ^2*β)
  have hfc (p : Plaquette 4 n) : Continuous (f p):=by
    dsimp only [f,clippedAction]
    fun_prop
  have hlin (A : Finset (Plaquette 4 n)) :
      (∫U,Real.exp (σ*β*(∑p∈A,f p U)) ∂μ)≤Real.exp (H*(A.card:ℝ)) := by
    apply le_trans _ (hsource A)
    apply integral_mono (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))
    intro U
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (mul_pos hσ hβ).le
    exact sum_le_sum (fun p _=>min_le_left _ _)
  have hsquare (A : Finset (Plaquette 4 n)) :
      (∫U,Real.exp (energyUpper*β*∑p∈A,(f p U)^2) ∂μ)≤Real.exp (G*(A.card:ℝ)):=
    (Mettapedia.ProbabilityTheory.FiniteExponentialSources.clipped_square_source μ A f hσ hβ
      energyUpper_pos.le hH hδ hthermal (fun p=>(hfc p).measurable) (fun p U=>clippedAction_bounds hδ0 p U)
      (fun S _=>CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))
      (fun S _=>hlin S)).2
  let w:=fractionalLoad j T
  have hw:=Mettapedia.ProbabilityTheory.FiniteExponentialSources.fractional_source μ
    (univ : Finset (Plaquette 4 n)) (fun p U=>energyUpper*β*(f p U)^2) (fun _=>G) w
    (fun p=>by fun_prop) (fun p=>(fractionalLoad_bounds j T p).1)
    (fun p=>(fractionalLoad_bounds j T p).2)
    (fun A _=>CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))
    (fun A _=>by simpa only [←mul_sum,sum_const,nsmul_eq_mul,mul_comm] using hsquare A)
  have hpoint (U : Field n) : β*clippedScalar j δ T U≤
      ∑p : Plaquette 4 n,w p*(energyUpper*β*(f p U)^2) := by
    apply (mul_le_mul_of_nonneg_left (clippedScalar_sourceLoad j δ T U) hβ.le).trans_eq
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    dsimp only [w,fractionalLoad,f]
    field_simp [energyUpper_pos.ne']
  apply le_trans (integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by
      unfold clippedScalar scalarEnergy scalarRow clippedAction
      fun_prop)) hw.1 (fun U=>Real.exp_le_exp.mpr (hpoint U)))
  apply hw.2.trans
  apply Real.exp_le_exp.mpr
  have hG : 0≤G:=by dsimp only [G];positivity [energyUpper_pos]
  change (∑p : Plaquette 4 n,w p*G)≤G*(T.card:ℝ)
  calc
    _=G*(∑p : Plaquette 4 n,w p):=by rw [mul_sum];apply sum_congr rfl;intro p _;ring
    _≤G*(T.card:ℝ):=mul_le_mul_of_nonneg_left (fractionalLoad_sum_le j T) hG

/-- Actual full first Wilson marginal, all fields integrated; j is the
reference index and not a nonlinear history depth. -/
theorem first_generated_clipped_scalar_source (n j : ℕ) {β s δ : ℝ}
    (hβ : 0<β) (hs : 4*β≤s) (hδ0 : 0≤δ)
    (hδ : 4*energyUpper*δ≤WilsonGeneratedSourceEntry.wilsonRate)
    (hthermal : 4*energyUpper*(WilsonGeneratedSourceEntry.entropy+1)^2≤
      WilsonGeneratedSourceEntry.wilsonRate^2*β)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫U,Real.exp (β*clippedScalar j δ T U)
      ∂fineLaw n (WilsonGeneratedSourceEntry.density n β s))≤
      Real.exp ((64*energyUpper*(WilsonGeneratedSourceEntry.entropy+1)^2/
        (WilsonGeneratedSourceEntry.wilsonRate^2*β))*(T.card:ℝ)) := by
  let μ:=fineLaw n (WilsonGeneratedSourceEntry.density n β s)
  let : IsProbabilityMeasure μ:=isProbabilityMeasure_normalizedLaw _ _
    (WilsonGeneratedSourceEntry.density_pos n β s)
  have hσ : 0<WilsonGeneratedSourceEntry.wilsonRate:=by
    unfold WilsonGeneratedSourceEntry.wilsonRate
    exact div_pos SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale_pos
      WilsonAveragedSmallLarge.energyWitnessCost_pos
  apply clipped_scalar_source_of_wilson_sources (doubleIndex n) j μ hβ hσ WilsonGeneratedSourceEntry.entropy_pos.le hδ0 hδ hthermal
  intro A
  have he : (WilsonGeneratedSourceEntry.wilsonRate/2)*(2*β)=WilsonGeneratedSourceEntry.wilsonRate*β:=by ring
  simpa only [he] using WilsonGeneratedSourceEntry.wilson_source n hβ hs A

def tailAction {n : ℕ} (δ : ℝ) (p : Plaquette 4 n) (U : Field n) : ℝ :=
  plaquetteAction p U-clippedAction δ p U

lemma tailAction_nonneg {n : ℕ} (δ : ℝ) (p : Plaquette 4 n) (U : Field n) :
    0≤tailAction δ p U:=sub_nonneg.mpr (min_le_left _ _)

lemma tailAction_eq_zero {n : ℕ} (δ : ℝ) (p : Plaquette 4 n) (U : Field n)
    (hU : plaquetteAction p U≤δ) : tailAction δ p U=0 := by
  simp only [tailAction,clippedAction,min_eq_left hU,sub_self]

lemma scalarRow_add {n : ℕ} (j : ℕ) (f g : Plaquette 4 n→ℝ) (p : Plaquette 4 n) (b : Bool) :
    scalarRow j (fun q=>f q+g q) p b=scalarRow j f p b+scalarRow j g p b := by
  simp only [scalarRow,mul_add,sum_add_distrib]

/-- Every clipped/tail cross term remains in the exact scalar reference. -/
theorem scalar_reference_split {n : ℕ} (j : ℕ) (δ : ℝ) (T : Finset (Plaquette 4 n)) (U : Field n) :
    (∑p∈T,scalarTerm j U p)=clippedScalar j δ T U+
      scalarEnergy j (fun q=>tailAction δ q U) T+
      ∑p∈T,((scalarRow j (fun q=>clippedAction δ q U) p false)*
        (scalarRow j (fun q=>tailAction δ q U) p false)+
        (scalarRow j (fun q=>clippedAction δ q U) p true)*
        (scalarRow j (fun q=>tailAction δ q U) p true)) := by
  have he : (fun q=>plaquetteAction q U)=(fun q=>clippedAction δ q U+tailAction δ q U):=by
    funext q;unfold tailAction;ring
  have hp (p : Plaquette 4 n) (b : Bool) : (row j U p b).re=
      -(scalarRow j (fun q=>clippedAction δ q U) p b+scalarRow j (fun q=>tailAction δ q U) p b) := by
    have h:=scalarRow_action j U p b
    rw [he,scalarRow_add] at h
    linarith only [h]
  unfold clippedScalar scalarEnergy scalarTerm
  simp_rw [hp,neg_sq]
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro p _
  ring

/-- A fixed positive local clipping threshold; the implementing kernel and
its physical width are unchanged. -/
def scalarCutoff : ℝ:=wilsonRate/(8*energyUpper)

def scalarPrice : ℝ:=64*energyUpper*(entropy+1)^2/wilsonRate^2

lemma wilsonRate_pos : 0<wilsonRate:=div_pos
  SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale_pos WilsonAveragedSmallLarge.energyWitnessCost_pos

lemma scalarCutoff_pos : 0<scalarCutoff:=div_pos wilsonRate_pos (by positivity [energyUpper_pos])
lemma scalarPrice_pos : 0<scalarPrice:=by unfold scalarPrice;positivity [energyUpper_pos,entropy_pos,wilsonRate_pos]

/-- A completely unconditioned, volume-uniform price for this explicit
regular reference interaction in the actual full first generated law. -/
theorem first_generated_scalar_price {β s : ℝ} (hβ : scalarPrice/16≤β) (hs : 4*β≤s)
    (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫U,Real.exp (β*clippedScalar j scalarCutoff T U) ∂fineLaw n (density n β s))≤
      Real.exp ((scalarPrice/β)*(T.card:ℝ)) := by
  have hb : 0<β:=lt_of_lt_of_le (by positivity [scalarPrice_pos]) hβ
  have hc : 4*energyUpper*scalarCutoff≤wilsonRate := by
    unfold scalarCutoff
    have he : 4*energyUpper*(wilsonRate/(8*energyUpper))=wilsonRate/2:=by field_simp [energyUpper_pos.ne'];ring
    rw [he]
    linarith only [wilsonRate_pos]
  have ht : 4*energyUpper*(entropy+1)^2≤wilsonRate^2*β := by
    have he : scalarPrice/16=(4*energyUpper*(entropy+1)^2)/wilsonRate^2:=by unfold scalarPrice;ring
    rw [he] at hβ
    exact (div_le_iff₀ (sq_pos_of_pos wilsonRate_pos)).mp hβ |>.trans_eq (mul_comm _ _)
  have h:=first_generated_clipped_scalar_source n j hb hs scalarCutoff_pos.le hc ht T
  convert h using 1
  unfold scalarPrice
  congr 2
  ring

/-- The cutoff, price and threshold all precede volume and reference index. -/
theorem first_generated_scalar_gain {ε β s : ℝ} (hε : 0<ε)
    (hβ : max (scalarPrice/16) (scalarPrice/ε)≤β) (hs : 4*β≤s)
    (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫U,Real.exp (β*clippedScalar j scalarCutoff T U) ∂fineLaw n (density n β s))≤
      Real.exp (ε*(T.card:ℝ)) := by
  have hb0:=le_trans (le_max_left _ _) hβ
  have hb : 0<β:=lt_of_lt_of_le (by positivity [scalarPrice_pos]) hb0
  have he : scalarPrice/β≤ε := by
    apply (div_le_iff₀ hb).mpr
    have hh:=(div_le_iff₀ hε).mp (le_trans (le_max_right _ _) hβ)
    nlinarith only [hh]
  exact (first_generated_scalar_price hb0 hs n j T).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)))

lemma first_generated_scalar_double_price {β s : ℝ} (hβ : scalarPrice/8≤β) (hs : 4*β≤s)
    (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫U,Real.exp (2*β*clippedScalar j scalarCutoff T U) ∂fineLaw n (density n β s))≤
      Real.exp ((2*scalarPrice/β)*(T.card:ℝ)) := by
  have hb : 0<β:=lt_of_lt_of_le (by positivity [scalarPrice_pos]) hβ
  let μ:=fineLaw n (density n β s)
  let : IsProbabilityMeasure μ:=isProbabilityMeasure_normalizedLaw _ _ (density_pos n β s)
  have hsigma : 0<wilsonRate/2:=div_pos wilsonRate_pos (by norm_num)
  have hc : 4*energyUpper*scalarCutoff≤wilsonRate/2:=by
    unfold scalarCutoff
    field_simp [energyUpper_pos.ne']
    ring_nf
    exact le_rfl
  have ht : 4*energyUpper*(entropy+1)^2≤(wilsonRate/2)^2*(2*β):=by
    have he : scalarPrice/8=(8*energyUpper*(entropy+1)^2)/wilsonRate^2:=by unfold scalarPrice;ring
    rw [he] at hβ
    have h:=(div_le_iff₀ (sq_pos_of_pos wilsonRate_pos)).mp hβ
    nlinarith only [h]
  have h:=clipped_scalar_source_of_wilson_sources (doubleIndex n) j μ (by positivity : 0<2*β)
    hsigma entropy_pos.le scalarCutoff_pos.le hc ht
    (fun A=>by
      have he : (wilsonRate/2)*(2*β)=wilsonRate*β:=by ring
      simpa only [he] using WilsonGeneratedSourceEntry.wilson_source n hb hs A) T
  convert h using 1
  unfold scalarPrice
  congr 2
  field_simp

/-- The unchanged raw source is retained under the same normalized first law. -/
theorem first_generated_marked_scalar_price {β s : ℝ} (hβ : scalarPrice/8≤β) (hs : 4*β≤s)
    (n j k : ℕ) (S T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫U,Real.exp (sourceRate*β*integerEnergy k T U)*
      Real.exp (β*clippedScalar j scalarCutoff S U) ∂fineLaw n (density n β s))≤
      Real.exp ((entropy/2)*(T.card:ℝ)+(scalarPrice/β)*(S.card:ℝ)) := by
  have hb : 0<β:=lt_of_lt_of_le (by positivity [scalarPrice_pos]) hβ
  let μ:=fineLaw n (density n β s)
  let : IsProbabilityMeasure μ:=isProbabilityMeasure_normalizedLaw _ _ (density_pos n β s)
  let a:=entropy*(T.card:ℝ)/2
  let b:=scalarPrice*(S.card:ℝ)/β
  let F:=fun U : Field (doubleIndex n)=>Real.exp (sourceRate*β*integerEnergy k T U-a)
  let G:=fun U : Field (doubleIndex n)=>Real.exp (β*clippedScalar j scalarCutoff S U-b)
  have hF : Continuous F:=by unfold F;fun_prop
  have hG : Continuous G:=by unfold G clippedScalar scalarEnergy scalarRow clippedAction;fun_prop
  have hFF (U : Field (doubleIndex n)) : (F U)^2=Real.exp (-2*a)*
      Real.exp ((2*sourceRate)*β*integerEnergy k T U):=by
    unfold F
    rw [←Real.exp_nat_mul,←Real.exp_add]
    refine congrArg Real.exp ?_
    ring
  have hGG (U : Field (doubleIndex n)) : (G U)^2=Real.exp (-2*b)*
      Real.exp (2*β*clippedScalar j scalarCutoff S U):=by
    unfold G
    rw [←Real.exp_nat_mul,←Real.exp_add]
    congr 1
    ring
  have hFi : Integrable (fun U=>(F U)^2) μ:=CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (hF.pow 2)
  have hGi : Integrable (fun U=>(G U)^2) μ:=CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (hG.pow 2)
  have hFb : (∫U,(F U)^2 ∂μ)≤1:=by
    simp_rw [hFF,integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (WilsonGeneratedSourceEntry.integer_source n k hb hs T)
      (Real.exp_pos _).le).trans_eq
    rw [←Real.exp_add]
    dsimp only [a]
    convert Real.exp_zero using 1
    congr 1
    ring
  have hGb : (∫U,(G U)^2 ∂μ)≤1:=by
    simp_rw [hGG,integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (first_generated_scalar_double_price hβ hs n j S)
      (Real.exp_pos _).le).trans_eq
    rw [←Real.exp_add]
    dsimp only [b]
    convert Real.exp_zero using 1
    congr 1
    ring
  have hprod : (∫U,F U*G U ∂μ)≤1:=by
    have h:=integral_mono (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (hF.mul hG))
      ((hFi.add hGi).div_const 2) (fun U=>by
        change F U*G U≤((F U)^2+(G U)^2)/2
        nlinarith only [sq_nonneg (F U-G U)])
    simp only [Pi.add_apply,Pi.mul_apply] at h
    rw [integral_div,integral_add hFi hGi] at h
    linarith only [h,hFb,hGb]
  have he (U : Field (doubleIndex n)) :
      Real.exp (sourceRate*β*integerEnergy k T U)*Real.exp (β*clippedScalar j scalarCutoff S U)=
      Real.exp (a+b)*(F U*G U):=by
    unfold F G
    simp only [←Real.exp_add]
    refine congrArg Real.exp ?_
    ring
  simp_rw [he,integral_const_mul]
  have h:=(mul_le_mul_of_nonneg_left hprod (Real.exp_pos (a+b)).le).trans_eq (mul_one _)
  convert h using 1
  congr 1
  dsimp only [a,b]
  ring

end Mettapedia.QuantumTheory.YangMills.WilsonReferenceScalar
