import Mettapedia.QuantumTheory.YangMills.WilsonGeneratedNormalizerMoments
import Mettapedia.QuantumTheory.YangMills.WilsonGeneratedRegularNormalization

/-!
# Large-field separation of the isolated kernel remainder

The exact finite-width remainder belongs to the coupled normalized kernel.
This module tests exponential estimates that separate it from the constraint
and retained interaction. All fields below use the actual sixteen ordered
common-endpoint paths on admissible tori.

On sides twelve, six and three, both kernel widths are `4 * beta`.
Under the full normalized first Wilson marginal, the exponential of the
negative next remainder on six fixed links is eventually at least
`exp (2 * beta)`. Thus no coupling-uniform bound holds for this isolated
unit-strength exponential. A positive-Haar-neighborhood argument, not just
a pointwise witness, proves this statement. The kernel normalizer and
incoming Wilson partition function are retained throughout.

This does not refute the complete coupled integration map, exclude smaller
exponential strengths, or supply the missing collar/reference comparison.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Finset MeasureTheory
open scoped Classical Quaternion Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonKernelRemainderSeparation

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot
  SU2WilsonCoordinates SU2WilsonAveragedPaths SU2WilsonAveragedBlock
  SU2WilsonAveragedClassical SU2WilsonAveragedNormalizer SU2WilsonAveragedKernel
  WilsonFiniteKernelExtraction MaxwellAveragedBlock WilsonBlockElimination

/-- The negative central element, represented in the existing SU(2) chart. -/
def centralMinus : SU2 := su2CartanElement Real.pi

lemma quaternion_centralMinus : quaternion centralMinus = -1 := by
  ext <;> simp [centralMinus, quaternion, su2CartanElement, su2CartanMatrix]

/-- A single negative central link on side six. -/
def spike : Field (doubleIndex 0) := fun l =>
  if l = (0, 0) then centralMinus else 1

/-- The six transverse coarse links incident to the origin. -/
def transverseLink : Fin 6 → Link 4 0 :=
  ![(0, 1), (0, 2), (0, 3), (-step 1, 1), (-step 2, 2), (-step 3, 3)]

lemma transverseLink_injective : Function.Injective transverseLink := by decide

def transverseLinks : Finset (Link 4 0) := univ.image transverseLink

lemma transverseLinks_card : transverseLinks.card = 6 := by
  rw [transverseLinks, card_image_of_injective _ transverseLink_injective]
  rfl

private def exponentField : Link 4 (doubleIndex 0) → Multiplicative ℤ := fun l =>
  Multiplicative.ofAdd (if l = (0, 0) then 1 else 0)

private lemma path_exponent : ∀ (i : Fin 6) (ε : Cell 4),
    Multiplicative.toAdd (path exponentField (transverseLink i) ε) =
      if ε 0 = 1 then (if i.val < 3 then 1 else -1) else 0 := by
  decide

private def powers (z : SU2) : Multiplicative ℤ →* SU2 where
  toFun a := z ^ Multiplicative.toAdd a
  map_one' := zpow_zero z
  map_mul' _a _b := zpow_add z _ _

private lemma spike_eq (l : Link 4 (doubleIndex 0)) :
    spike l = powers centralMinus (exponentField l) := by
  simp only [spike, exponentField, powers, MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs <;> simp

private lemma walk_map {A B : Type*} [Group A] [Group B] (f : A →* B)
    {n : ℕ} (U : Link 4 n → A) (x : Site 4 n) (ds : List (Fin 4)) :
    walk (fun l => f (U l)) x ds = f (walk U x ds) := by
  induction ds generalizing x with
  | nil => simp [walk]
  | cons μ ds ih => simp only [walk, ih, map_mul]

private lemma path_map {A B : Type*} [Group A] [Group B] (f : A →* B)
    {n : ℕ} (U : Link 4 (doubleIndex n) → A) (l : Link 4 n) (ε : Cell 4) :
    path (fun e => f (U e)) l ε = f (path U l ε) := by
  simp only [path, connector, walk_map, map_mul, map_inv]

lemma quaternion_path_spike (i : Fin 6) (ε : Cell 4) :
    quaternion (path spike (transverseLink i) ε) =
      if ε 0 = 1 then -1 else 1 := by
  have hf : spike = fun l => powers centralMinus (exponentField l) := funext spike_eq
  rw [hf, path_map]
  change quaternion (centralMinus ^ Multiplicative.toAdd
    (path exponentField (transverseLink i) ε)) = _
  rw [path_exponent]
  split_ifs <;> simp [quaternion_centralMinus]

lemma mean_spike_transverse (i : Fin 6) : mean spike (transverseLink i) = 0 := by
  have hc : (univ.filter (fun ε : Cell 4 => ε 0 = 1)).card = 8 := by decide
  have hd : (univ.filter (fun ε : Cell 4 => ¬ ε 0 = 1)).card = 8 := by decide
  simp only [mean, quaternion_path_spike]
  rw [sum_ite]
  simp [hc, hd]

lemma mean_spike_zero {l : Link 4 0} (hl : l ∈ transverseLinks) : mean spike l = 0 := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hl
  exact mean_spike_transverse i

private lemma walk_one {n : ℕ} (x : Site 4 n) (ds : List (Fin 4)) :
    walk (1 : Field n) x ds = 1 := by
  induction ds generalizing x with
  | nil => rfl
  | cons μ ds ih => simp [walk, ih]

private lemma mean_one {n : ℕ} (l : Link 4 n) : mean (1 : Field (doubleIndex n)) l = 1 := by
  simp [mean, path, connector, walk_one, Cell]
  ext <;> norm_num [Quaternion.re_smul, QuaternionAlgebra.re_ofNat,
    QuaternionAlgebra.imI_ofNat, QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat]

/-- The incoming identity field pays only for the single negative output link. -/
lemma softPenalty_spike_one : softPenalty spike 1 = 2 := by
  unfold softPenalty
  simp_rw [mean_one]
  rw [sum_eq_single (0, 0)]
  · norm_num [spike, SU2WilsonAveragedKernel.pairing, quaternion_centralMinus]
  · intro l _ hl
    simp [spike, hl, SU2WilsonAveragedKernel.pairing]
  · simp

/-- The isolated remainder has a negative quadratic-in-defect leading term. -/
lemma neg_remainder_lower {s : ℝ} (hs : 0 ≤ s) (q : ℍ) (hq : ‖q‖ ≤ 1) :
    s / 2 * (1 - ‖q‖) ^ 2 - kernelCorrection s ≤ -remainder s q := by
  rw [remainder_eq]
  have hR := SU2WilsonAveragedEntropy.radialRemainder_le_kernelCorrection hs (norm_nonneg q)
  have hc := coefficient_nonneg hs
  have hunit : 0 ≤ 1 - ‖q‖ ^ 2 := by nlinarith only [norm_nonneg q, hq]
  have hret := mul_nonneg (show 0 ≤ coefficient s / 2 by positivity) hunit
  unfold radial
  linarith

def defectSum (V : Field (doubleIndex 0)) : ℝ :=
  ∑ l ∈ transverseLinks, (1 - ‖mean V l‖) ^ 2

private lemma continuous_defectSum : Continuous defectSum := by
  apply continuous_finsetSum
  intro l _
  exact (continuous_const.sub (continuous_mean l).norm).pow 2

lemma defectSum_spike : defectSum spike = 6 := by
  have he : defectSum spike = ∑ _l ∈ transverseLinks, (1 : ℝ) := by
    apply sum_congr rfl
    intro l hl
    rw [mean_spike_zero hl]
    norm_num
  rw [he]
  simp [transverseLinks_card]

private def actionFunctional (n : ℕ) (f : C(Field (doubleIndex n), ℝ)) :
    C(Field (doubleIndex n) × Field (doubleIndex (doubleIndex n)), ℝ) :=
  ⟨fun p => SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex (doubleIndex n)) p.2 +
    4 * softPenalty p.1 p.2 - 2 * f p.1,
    (((SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex (doubleIndex n))).continuous.comp
      continuous_snd).add (continuous_const.mul (continuous_softPenalty (n := doubleIndex n)))).sub
      (continuous_const.mul (f.continuous.comp continuous_fst))⟩

private lemma actionFunctional_apply (n : ℕ) (f : C(Field (doubleIndex n), ℝ))
    (p : Field (doubleIndex n) × Field (doubleIndex (doubleIndex n))) :
    actionFunctional n f p = SU2WilsonAssembly.ScaleTwo.totalAction
      (doubleIndex (doubleIndex n)) p.2 + 4 * softPenalty p.1 p.2 - 2 * f p.1 := rfl

/-- A continuous action for testing the isolated remainder under the actual
first generated law. It retains the incoming Wilson action and soft penalty. -/
def testAction : C(Field (doubleIndex 0) × Field (doubleIndex (doubleIndex 0)), ℝ) :=
  actionFunctional 0 ⟨defectSum, continuous_defectSum⟩

lemma testAction_apply (p : Field (doubleIndex 0) × Field (doubleIndex (doubleIndex 0))) :
    testAction p = SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex (doubleIndex 0)) p.2 +
      4 * softPenalty p.1 p.2 - 2 * defectSum p.1 := actionFunctional_apply 0 _ p

private lemma totalAction_one (n : ℕ) : SU2WilsonAssembly.ScaleTwo.totalAction n 1 = 0 := by
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  apply sum_eq_zero
  intro p _
  simp [holonomy, SU2WilsonBlockIntegration.potential, specialUnitaryWilsonPotential,
    Matrix.trace, Fin.sum_univ_two]

private lemma actionFunctional_one (n : ℕ) (f : C(Field (doubleIndex n), ℝ))
    (V : Field (doubleIndex n)) : actionFunctional n f (V, 1) =
      4 * softPenalty V 1 - 2 * f V := by
  rw [actionFunctional_apply, totalAction_one, zero_add]

attribute [local irreducible] spike defectSum in
lemma testAction_witness : testAction (spike, 1) = -4 := by
  calc
    _ = 4 * softPenalty spike 1 - 2 * defectSum spike := actionFunctional_one 0 ⟨defectSum, continuous_defectSum⟩ spike
    _ = -4 := by rw [softPenalty_spike_one, defectSum_spike]; norm_num

private lemma rho_lower {s : ℝ} (hs : 0 ≤ s) (q : ℍ) (v : SU2) :
    Real.exp (-s * (‖q‖ - pairing v q)) ≤ rho s q v := by
  rw [← Real.exp_log (rho_pos s q v)]
  apply Real.exp_le_exp.mpr
  rw [rho, Real.log_div (weight_pos s q v).ne' (Z_pos s q).ne']
  simp only [weight, ContinuousMap.coe_mk, Real.log_exp]
  linarith only [log_Z_le hs q]

/-- A lower bound for the actual normalized product kernel. -/
lemma density_lower {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (V : Field n) (U : Field (doubleIndex n)) :
    Real.exp (-s * softPenalty V U) ≤ density n s (V, U) := by
  calc
    _ = ∏ l : Link 4 n, Real.exp (-s * (‖mean U l‖ - pairing (V l) (mean U l))) := by
      rw [← Real.exp_sum]
      refine congrArg Real.exp ?_
      simp only [softPenalty, mul_sum]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
      (fun l _ => rho_lower hs (mean U l) (V l))

private lemma wilsonDensity_exp (n : ℕ) (β : ℝ) (U : Field (doubleIndex n)) :
    SU2WilsonAveragedBlock.wilsonDensity n β U =
      Real.exp (-β * SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U) := by
  have he (p : Plaquette 4 (doubleIndex n)) :
      (SU2BoundaryResponse.model (doubleIndex n) univ).φ p = SU2BoundaryResponse.plaquetteEnergy := by
    simp only [SU2BoundaryResponse.model, InhomogeneousWilsonCrossing.Model.masked,
      Finset.mem_univ, ite_true]
  change (∏ p : Plaquette 4 (doubleIndex n), Real.exp (-β * StrongCouplingCrossing.potential
    ((SU2BoundaryResponse.model (doubleIndex n) univ).φ p) p U)) = _
  rw [← Real.exp_sum, SU2WilsonAssembly.ScaleTwo.totalAction_apply, mul_sum]
  refine congrArg Real.exp (sum_congr rfl ?_)
  intro p _
  rw [he]
  rfl

/-- The exponential of the negative remainder on just six fixed links. -/
def testMark (β : ℝ) : C(Field (doubleIndex 0), ℝ) :=
  ⟨fun V => Real.exp (-(∑ l ∈ transverseLinks, remainder (4 * β) (mean V l))),
    by
      have h : Continuous (fun V : Field (doubleIndex 0) =>
          ∑ l ∈ transverseLinks, remainder (4 * β) (mean V l)) := by
        apply continuous_finsetSum
        intro l _
        exact (contDiff_remainder (4 * β) 0).continuous.comp (continuous_mean l)
      exact h.neg.rexp⟩

private lemma testMark_lower {β : ℝ} (hβ : 0 ≤ β) (V : Field (doubleIndex 0)) :
    Real.exp (2 * β * defectSum V - 6 * kernelCorrection (4 * β)) ≤ testMark β V := by
  apply Real.exp_le_exp.mpr
  have h := sum_le_sum (s := transverseLinks) (fun l _ =>
    neg_remainder_lower (by positivity : 0 ≤ 4 * β) (mean V l) (norm_mean_le V l))
  simp only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    transverseLinks_card, Nat.cast_ofNat, sum_neg_distrib] at h
  change 2 * β * defectSum V - 6 * kernelCorrection (4 * β) ≤ _
  simpa only [show 4 * β / 2 = 2 * β by ring, defectSum] using h

attribute [local irreducible] SU2WilsonAveragedBlock.wilsonDensity density
private lemma raw_integrand_lower {β : ℝ} (hβ : 0 ≤ β)
    (p : Field (doubleIndex 0) × Field (doubleIndex (doubleIndex 0))) :
    Real.exp (-6 * kernelCorrection (4 * β)) * Real.exp (-β * testAction p) ≤
      WilsonKernelTransport.joint volume (kernel (doubleIndex 0) (4 * β))
        (SU2WilsonAveragedBlock.wilsonDensity (doubleIndex 0) β) p * testMark β p.1 := by
  have hk := density_lower (by positivity : 0 ≤ 4 * β) p.1 p.2
  have hm := testMark_lower hβ p.1
  have hmul := mul_le_mul
    (mul_le_mul_of_nonneg_left hk (Real.exp_pos
      (-β * SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex (doubleIndex 0)) p.2)).le)
    hm (Real.exp_pos _).le
    (mul_nonneg (Real.exp_pos _).le (density_pos (doubleIndex 0) (4 * β) p).le)
  change _ ≤ SU2WilsonAveragedBlock.wilsonDensity (doubleIndex 0) β p.2 *
    density (doubleIndex 0) (4 * β) p * testMark β p.1
  rw [wilsonDensity_exp]
  calc
    _ = Real.exp (-β * SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex (doubleIndex 0)) p.2) *
        Real.exp (-(4 * β) * softPenalty p.1 p.2) *
        Real.exp (2 * β * defectSum p.1 - 6 * kernelCorrection (4 * β)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine congrArg Real.exp ?_
      rw [testAction_apply]
      ring
    _ ≤ _ := hmul

private lemma actual_mean_lower {β : ℝ} (hβ : 0 ≤ β) :
    Real.exp (-6 * kernelCorrection (4 * β)) *
        (∫ p, Real.exp (-β * testAction p)
          ∂(volume : Measure (Field (doubleIndex 0))).prod volume) ≤
      ∫ V, testMark β V ∂fineLaw 0 (WilsonGeneratedSourceEntry.density 0 β (4 * β)) := by
  let μ : Measure (Field (doubleIndex 0) × Field (doubleIndex (doubleIndex 0))) :=
    volume.prod volume
  let W := SU2WilsonAveragedBlock.wilsonDensity (doubleIndex 0) β
  let D := WilsonKernelTransport.joint volume (kernel (doubleIndex 0) (4 * β)) W
  have hW := wilsonDensity_pos (doubleIndex 0) β
  have hD := WilsonKernelTransport.joint_pos volume (kernel (doubleIndex 0) (4 * β)) W hW
  have heq : (∫ V, testMark β V
      ∂fineLaw 0 (WilsonGeneratedSourceEntry.density 0 β (4 * β))) =
      (∫ p, D p * testMark β p.1 ∂μ) / ∫ U, W U := by
    change (∫ V, testMark β V ∂coarseLaw (doubleIndex 0) (4 * β) W) = _
    rw [← integral_joint_coarse (doubleIndex 0) (4 * β) W
      hW (testMark β)]
    change (∫ p, ((testMark β).comp ⟨Prod.fst, continuous_fst⟩) p
      ∂normalizedLaw μ D) = _
    rw [integral_normalizedLaw μ D hD]
    unfold expectation
    rw [WilsonKernelTransport.partition_joint]
    rfl
  have hint := CompactTransferGap.IntegralKernel.integrable_continuous_fun μ
    (D.continuous.mul ((testMark β).continuous.comp continuous_fst))
  have hraw := integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul testAction.continuous))))
    hint (raw_integrand_lower hβ)
  change (∫ p, Real.exp (-6 * kernelCorrection (4 * β)) * Real.exp (-β * testAction p) ∂μ) ≤
    ∫ p, D p * testMark β p.1 ∂μ at hraw
  rw [integral_const_mul] at hraw
  have hnum : 0 ≤ ∫ p, D p * testMark β p.1 ∂μ :=
    integral_nonneg fun p => mul_nonneg (hD p).le (Real.exp_pos _).le
  have hden := partition_pos volume W hW
  have hden1 : (∫ U, W U) ≤ 1 := by
    have h := integral_mono
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume W.continuous)
      (integrable_const (1 : ℝ)) (fun U => show W U ≤ 1 from by
        rw [show W U = _ from wilsonDensity_exp (doubleIndex 0) β U]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hβ) (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ U)))
    simpa using h
  rw [heq]
  exact hraw.trans ((le_div_iff₀ hden).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hden1 hnum]))

/-- A fixed admissible torus already precludes a coupling-uniform exponential
budget for the isolated negative remainder. Both actual kernel widths are
`4 * beta`; the incoming law is the full normalized first Wilson marginal. -/
theorem exists_threshold_exponential_growth : ∃ B : ℝ, ∀ β : ℝ, B ≤ β →
    Real.exp (2 * β) ≤
      ∫ V, testMark β V ∂fineLaw 0 (WilsonGeneratedSourceEntry.density 0 β (4 * β)) := by
  let μ : Measure (Field (doubleIndex 0) × Field (doubleIndex (doubleIndex 0))) :=
    volume.prod volume
  obtain ⟨B, hB⟩ := exists_threshold_neg_log_integral_exp_le μ testAction (spike, 1)
    (show (0 : ℝ) < 1 by norm_num)
  refine ⟨max B 40000, ?_⟩
  intro β hβ
  obtain ⟨hb, hI⟩ := hB β ((le_max_left _ _).trans hβ)
  have hb40 : 40000 ≤ β := (le_max_right _ _).trans hβ
  have hc := kernelCorrection_le_sqrt (show 0 ≤ 4 * β by positivity)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hc
  norm_num at hc
  have hroot : 200 ≤ Real.sqrt β := by
    nlinarith only [Real.sq_sqrt hb.le, Real.sqrt_nonneg β, hb40]
  have hcorr : 6 * kernelCorrection (4 * β) ≤ β := by
    nlinarith only [hc, Real.sq_sqrt hb.le,
      mul_nonneg (sub_nonneg.mpr hroot) (show 0 ≤ Real.sqrt β + 8 by positivity)]
  have hpos : 0 < ∫ p, Real.exp (-β * testAction p) ∂μ :=
    partition_pos μ ⟨fun p => Real.exp (-β * testAction p),
      Real.continuous_exp.comp (continuous_const.mul testAction.continuous)⟩ (fun _ => Real.exp_pos _)
  rw [testAction_witness] at hI
  have hlog : 3 * β ≤ Real.log (∫ p, Real.exp (-β * testAction p) ∂μ) := by
    have h := (div_le_iff₀ hb).mp hI
    linarith
  have hexp : Real.exp (3 * β) ≤ ∫ p, Real.exp (-β * testAction p) ∂μ := by
    simpa only [Real.exp_log hpos] using Real.exp_le_exp.mpr hlog
  calc
    _ ≤ Real.exp (-6 * kernelCorrection (4 * β)) * Real.exp (3 * β) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hcorr])
    _ ≤ Real.exp (-6 * kernelCorrection (4 * β)) *
        (∫ p, Real.exp (-β * testAction p) ∂μ) :=
      mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
    _ ≤ _ := actual_mean_lower hb.le

/-- There is no finite uniform price even at this one admissible volume. -/
theorem not_uniform_exponential_bound : ¬ ∃ C : ℝ, ∀ β : ℝ, 1 ≤ β →
    (∫ V, testMark β V ∂fineLaw 0 (WilsonGeneratedSourceEntry.density 0 β (4 * β))) ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨B, hB⟩ := exists_threshold_exponential_growth
  let β := max B (max 1 (|C| + 1))
  have hbB : B ≤ β := le_max_left _ _
  have hb1 : 1 ≤ β := (le_max_left _ _).trans (le_max_right _ _)
  have hbC : |C| + 1 ≤ β := (le_max_right _ _).trans (le_max_right _ _)
  have hlow := hB β hbB
  have hhigh := hC β hb1
  have he := Real.add_one_le_exp (2 * β)
  linarith only [hlow, hhigh, he, hbC, le_abs_self C, abs_nonneg C]

end Mettapedia.QuantumTheory.YangMills.WilsonKernelRemainderSeparation

namespace Mettapedia.QuantumTheory.YangMills.WilsonKernelRemainderSeparation
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonAveragedBlock
open SU2WilsonAveragedKernel WilsonGeneratedRegularNormalization WilsonBlockElimination

/-- The isolated bad complement still needs its coupled kinetic cost.
This does not obstruct the complete normalized integration map. -/
theorem complement_exponential_growth : ∃B : ℝ,1≤B ∧ ∀β : ℝ,B≤β→∀p : ℝ,0<p→
    regularityPrice*p^4≤β→
    Real.exp (2*β-6)≤
      ∫U,Real.exp (-(∑l∈transverseLinks,complementRemainder (4*β) (p/Real.sqrt β) 0 l U))
        ∂fineLaw 0 (WilsonGeneratedSourceEntry.density 0 β (4*β)) :=by
  obtain ⟨B,hB⟩:=exists_threshold_exponential_growth
  refine ⟨max B 1,le_max_right _ _,?_⟩
  intro β hβ p hp hcap
  have hβ1 : 1≤β:=(le_max_right _ _).trans hβ
  have hβ0 : 0<β:=by linarith only [hβ1]
  let μ:=fineLaw 0 (WilsonGeneratedSourceEntry.density 0 β (4*β))
  let : IsProbabilityMeasure μ:=isProbabilityMeasure_normalizedLaw volume _
    (WilsonGeneratedSourceEntry.density_pos 0 β (4*β))
  have hpoint (U : Field (doubleIndex 0)) : testMark β U≤
      Real.exp 6*Real.exp (-(∑l∈transverseLinks,complementRemainder (4*β) (p/Real.sqrt β) 0 l U)) :=by
    have hr (l : Link 4 0) (_ : l∈transverseLinks) :
        |regularRemainder (4*β) (p/Real.sqrt β) 0 l U|≤1:=
      regularRemainder_unit hβ1 (by positivity) (by linarith only [hβ0]) hp hcap 0 l U
    have hsum:=(abs_sum_le_sum_abs (s:=transverseLinks)
      (f:=fun l=>regularRemainder (4*β) (p/Real.sqrt β) 0 l U)).trans (sum_le_sum hr)
    simp only [sum_const,nsmul_eq_mul,mul_one,transverseLinks_card,Nat.cast_ofNat] at hsum
    have hin : insertion (4*β) (p/Real.sqrt β) (-1) 0 transverseLinks U≤6:=by
      rw [insertion_apply]
      linarith only [(abs_le.mp hsum).1]
    change Real.exp (-(∑l∈transverseLinks,WilsonFiniteKernelExtraction.remainder (4*β) (SU2WilsonAveragedPaths.mean U l)))≤_
    rw [remainder_exponential_split]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hin) (Real.exp_pos _).le
  have hi:=integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (testMark β).continuous)
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by fun_prop)) hpoint
  rw [integral_const_mul] at hi
  have hlo:=hB β ((le_max_left _ _).trans hβ)
  rw [Real.exp_sub]
  apply (div_le_iff₀ (Real.exp_pos 6)).mpr
  exact (hlo.trans hi).trans_eq (mul_comm _ _)
end Mettapedia.QuantumTheory.YangMills.WilsonKernelRemainderSeparation
