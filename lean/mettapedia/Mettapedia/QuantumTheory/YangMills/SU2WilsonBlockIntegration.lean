import Mettapedia.QuantumTheory.YangMills.SU2WilsonBlockPilot
import Mettapedia.QuantumTheory.YangMills.WilsonSeparator
import Mettapedia.QuantumTheory.YangMills.StrongCouplingCrossing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mettapedia.Analysis.CompactMeanContinuousRate

/-!
# Exact integration of the four-dimensional SU(2) Wilson block

The existing matrix-group Wilson block is identified with continuous positive
boundary elimination. The boundary/internal coordinate split preserves the
actual normalized Haar product law. In particular its partition function is
positive and continuous, and its effective action is a continuous logarithm.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open MeasureTheory
open scoped Topology BigOperators Matrix.Norms.Elementwise

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonBlockIntegration

open SU2WilsonBlockPilot WilsonBlockElimination CompactTransferGap

instance su2SecondCountableTopology : SecondCountableTopology SU2 := by
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  exact TopologicalSpace.secondCountableTopology_induced SU2
    (Matrix (Fin 2) (Fin 2) ℂ) Subtype.val

/-- The genuine matrix SU(2) Wilson potential as a continuous function. -/
def potential : C(SU2, ℝ) :=
  ⟨specialUnitaryWilsonPotential (Fin 2), by
    change Continuous (fun U : SU2 => 1 - (Matrix.trace U.1).re / Fintype.card (Fin 2))
    exact continuous_const.sub ((Complex.continuous_re.comp
      continuous_subtype_val.matrix_trace).div_const _)⟩

theorem potential_bounds (U : SU2) : 0 ≤ potential U ∧ potential U ≤ 2 := by
  have hentry (i : Fin 2) : |(U.1 i i).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (entry_norm_bound_of_unitary
      (Matrix.specialUnitaryGroup_le_unitaryGroup U.2) i i)
  have h₀ := abs_le.mp (hentry 0)
  have h₁ := abs_le.mp (hentry 1)
  change 0 ≤ 1 - (Matrix.trace U.1).re / Fintype.card (Fin 2) ∧
    1 - (Matrix.trace U.1).re / Fintype.card (Fin 2) ≤ 2
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Complex.add_re, Fintype.card_fin, Nat.cast_ofNat]
  constructor <;> linarith

@[simp] theorem potential_cartan (t : ℝ) : potential (su2CartanElement t)=1-Real.cos t := by
  change 1-(Matrix.trace (su2CartanMatrix t)).re/(Fintype.card (Fin 2):ℝ)=_
  simp [Matrix.trace,Fin.sum_univ_two,su2CartanMatrix,-Complex.ofReal_cos,-Complex.ofReal_sin]

theorem potential_cartan_le (t : ℝ) : potential (su2CartanElement t)≤t^2/2 := by
  rw [potential_cartan]
  linarith [Real.one_sub_sq_div_two_le_cos (x:=t)]

/-! ## Local derivatives of the Wilson plaquette -/

/-- A normalized trace contribution to an action derivative. -/
def traceScore (U : SU2) : ℝ := -(Matrix.trace U.val).re / 2

theorem traceScore_eq_potential_sub_one (U : SU2) : traceScore U = potential U - 1 := by
  change -(Matrix.trace U.val).re / 2 =
    (1 - (Matrix.trace U.val).re / Fintype.card (Fin 2)) - 1
  norm_num
  ring

theorem abs_traceScore_le (U : SU2) : |traceScore U| ≤ 1 := by
  rw [traceScore_eq_potential_sub_one, abs_le]
  have h := potential_bounds U
  constructor <;> linarith

@[fun_prop] theorem continuous_traceScore : Continuous traceScore := by
  unfold traceScore
  exact (Complex.continuous_re.comp continuous_subtype_val.matrix_trace).neg.div_const 2

/-- The central half-turn negates the defining matrix. -/
theorem su2CartanElement_pi_val : (su2CartanElement Real.pi).val = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2CartanElement, su2CartanMatrix]

theorem traceScore_flip (U : SU2) :
    traceScore (su2CartanElement Real.pi * U) = -traceScore U := by
  simp only [traceScore, Submonoid.coe_mul, su2CartanElement_pi_val, neg_mul, one_mul,
    Matrix.trace_neg, Complex.neg_re]
  ring

@[simp] theorem traceScore_one : traceScore (1 : SU2) = -1 := by
  norm_num [traceScore, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply]

theorem integral_traceScore_zero : (∫ U : SU2, traceScore U) = 0 := by
  have h := integral_mul_left_eq_self (μ := (volume : Measure SU2)) traceScore (su2CartanElement Real.pi)
  simp only [traceScore_flip, integral_neg] at h
  linarith



/-! ## One-link Haar Ward identities and coupling comparison -/

namespace Thermal

def scalar (U : SU2) : ℝ := -traceScore U

@[fun_prop] theorem continuous_scalar : Continuous scalar := continuous_traceScore.neg

theorem scalar_bounds (U : SU2) : -1 ≤ scalar U ∧ scalar U ≤ 1 := by
  have h := abs_le.mp (abs_traceScore_le U)
  constructor <;> dsimp [scalar] <;> linarith

theorem potential_eq (U : SU2) : potential U = 1-scalar U := by
  rw [scalar, traceScore_eq_potential_sub_one]
  ring

theorem matrix_entries (U : SU2) :
    U.val 1 1 = star (U.val 0 0) ∧ U.val 1 0 = -star (U.val 0 1) := by
  have hd := (Matrix.mem_specialUnitaryGroup_iff.mp U.property).2
  have h := su2_matrix_inv U
  rw [Matrix.inv_def, hd] at h
  simp only [Ring.inverse_one, one_smul, Matrix.adjugate_fin_two] at h
  constructor
  · simpa [Matrix.star_eq_conjTranspose] using congrArg (fun A => A 0 0) h
  · have hh := congrArg (fun A => A 1 0) h
    simpa [Matrix.star_eq_conjTranspose] using congrArg Neg.neg hh

theorem scalar_entry (U : SU2) : scalar U = (U.val 0 0).re := by
  simp only [scalar, traceScore, neg_div, neg_neg, Matrix.trace, Fin.sum_univ_two,
    Matrix.diag_apply, Complex.add_re, (matrix_entries U).1, Complex.star_def, Complex.conj_re]
  ring

theorem coordinates_sq (U : SU2) :
    (U.val 0 0).re^2+(U.val 0 0).im^2+(U.val 0 1).re^2+(U.val 0 1).im^2=1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp
    (Matrix.specialUnitaryGroup_le_unitaryGroup U.property)
  have hh := congrArg (fun A => (A 0 0).re) h
  simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Complex.mul_re, pow_two, add_assoc] using hh

def axisMatrix (i : Fin 3) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  match i with
  | 0 => !![Real.cos t, Complex.I*Real.sin t; Complex.I*Real.sin t, Real.cos t]
  | 1 => su2CartanMatrix t
  | 2 => !![(Real.cos t:ℂ)+Complex.I*Real.sin t, 0; 0, (Real.cos t:ℂ)-Complex.I*Real.sin t]

theorem axisMatrix_mem (i : Fin 3) (t : ℝ) :
    axisMatrix i t ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  fin_cases i
  · rw [Matrix.mem_specialUnitaryGroup_iff]
    constructor
    · rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [axisMatrix, Matrix.mul_apply, Fin.sum_univ_two, star,
          Matrix.conjTranspose_apply, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
        nlinarith [Real.sin_sq_add_cos_sq t]
    · apply Complex.ext <;> simp [axisMatrix, Matrix.det_fin_two,
        -Complex.ofReal_cos, -Complex.ofReal_sin] <;> nlinarith [Real.sin_sq_add_cos_sq t]
  · exact su2CartanMatrix_mem t
  · rw [Matrix.mem_specialUnitaryGroup_iff]
    constructor
    · rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [axisMatrix, Matrix.mul_apply, Fin.sum_univ_two, star,
          Matrix.conjTranspose_apply, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
        nlinarith [Real.sin_sq_add_cos_sq t]
    · apply Complex.ext <;> simp [axisMatrix, Matrix.det_fin_two,
        -Complex.ofReal_cos, -Complex.ofReal_sin] <;> nlinarith [Real.sin_sq_add_cos_sq t]

def axis (i : Fin 3) (t : ℝ) : SU2 := ⟨axisMatrix i t,axisMatrix_mem i t⟩

def component (i : Fin 3) (U : SU2) : ℝ :=
  match i with
  | 0 => -(U.val 0 1).im
  | 1 => -(U.val 0 1).re
  | 2 => -(U.val 0 0).im

@[fun_prop] theorem continuous_component (i : Fin 3) : Continuous (component i) := by
  fin_cases i
  · change Continuous (fun U : SU2 => -(U.val 0 1).im)
    exact (Complex.continuous_im.comp ((continuous_apply 1).comp ((continuous_apply 0).comp (continuous_subtype_val : Continuous (fun U : SU2 => U.val))))).neg
  · change Continuous (fun U : SU2 => -(U.val 0 1).re)
    exact (Complex.continuous_re.comp ((continuous_apply 1).comp ((continuous_apply 0).comp (continuous_subtype_val : Continuous (fun U : SU2 => U.val))))).neg
  · change Continuous (fun U : SU2 => -(U.val 0 0).im)
    exact (Complex.continuous_im.comp ((continuous_apply 0).comp ((continuous_apply 0).comp (continuous_subtype_val : Continuous (fun U : SU2 => U.val))))).neg

theorem sum_component_sq (U : SU2) :
    (∑ i : Fin 3, component i U ^2) = 1-scalar U^2 := by
  simp only [Fin.sum_univ_three, component, neg_sq, scalar_entry]
  nlinarith [coordinates_sq U]

theorem scalar_axis (i : Fin 3) (t : ℝ) (U : SU2) :
    scalar (axis i t * U) = Real.cos t*scalar U+Real.sin t*component i U := by
  rw [scalar_entry, scalar_entry]
  have h := matrix_entries U
  fin_cases i <;>
    simp [axis, axisMatrix, component, su2CartanMatrix, Matrix.mul_apply,
      Fin.sum_univ_two, h.1, h.2, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring

theorem component_axis (i : Fin 3) (t : ℝ) (U : SU2) :
    component i (axis i t * U) = -Real.sin t*scalar U+Real.cos t*component i U := by
  rw [scalar_entry]
  have h := matrix_entries U
  fin_cases i <;>
    simp [axis, axisMatrix, component, su2CartanMatrix, Matrix.mul_apply,
      Fin.sum_univ_two, h.1, h.2, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring



theorem ward_axis (i : Fin 3) (κ : ℝ) :
    (∫ U : SU2, (-scalar U+κ*(component i U)^2)*Real.exp (κ*scalar U)) = 0 := by
  let a (t : ℝ) (U : SU2) := Real.cos t*scalar U+Real.sin t*component i U
  let b (t : ℝ) (U : SU2) := -Real.sin t*scalar U+Real.cos t*component i U
  let f (t : ℝ) (U : SU2) := b t U*Real.exp (κ*a t U)
  let rate (t : ℝ) (U : SU2) := (-a t U+κ*(b t U)^2)*Real.exp (κ*a t U)
  have hf : Continuous f.uncurry := by dsimp [f,b,a,Function.uncurry]; fun_prop
  have hr : Continuous rate.uncurry := by dsimp [rate,b,a,Function.uncurry]; fun_prop
  have hd (t : ℝ) (U : SU2) : HasDerivAt (fun s => f s U) (rate t U) t := by
    have ha : HasDerivAt (fun s => a s U) (b t U) t := by
      convert ((Real.hasDerivAt_cos t).mul_const (scalar U)).add
        ((Real.hasDerivAt_sin t).mul_const (component i U)) using 1 <;> try rfl
    have hb : HasDerivAt (fun s => b s U) (-a t U) t := by
      convert ((Real.hasDerivAt_sin t).neg.mul_const (scalar U)).add
        ((Real.hasDerivAt_cos t).mul_const (component i U)) using 1 <;> try rfl
      all_goals simp only [a]; ring
    convert hb.mul ((ha.const_mul κ).exp) using 1 <;> try rfl
    all_goals simp only [rate]; ring
  have hi := Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous
    (volume : Measure SU2) f rate hf hr hd 0
  have he (t : ℝ) : (∫ U : SU2, f t U) =
      ∫ U : SU2, component i U*Real.exp (κ*scalar U) := by
    have h := integral_mul_left_eq_self (μ := (volume : Measure SU2))
      (fun U => component i U*Real.exp (κ*scalar U)) (axis i t)
    simpa only [component_axis,scalar_axis,f,a,b] using h
  simp_rw [he] at hi
  have hz := hi.unique (hasDerivAt_const 0 (∫ U : SU2, component i U*Real.exp (κ*scalar U)))
  simpa only [rate,a,b,Real.cos_zero,Real.sin_zero,zero_mul,one_mul,add_zero,
    zero_add,neg_zero] using hz

theorem ward (κ : ℝ) :
    (∫ U : SU2, (κ*(1-scalar U^2)-3*scalar U)*Real.exp (κ*scalar U)) = 0 := by
  have hi (i : Fin 3) : Integrable
      (fun U : SU2 => (-scalar U+κ*(component i U)^2)*Real.exp (κ*scalar U)) volume :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have he (U : SU2) :
      (κ*(1-scalar U^2)-3*scalar U)*Real.exp (κ*scalar U) =
      ∑ i : Fin 3, (-scalar U+κ*(component i U)^2)*Real.exp (κ*scalar U) := by
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, sum_component_sq]
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [ward_axis,Finset.sum_const_zero]



private theorem scalar_defect_le (κ a : ℝ) (hκ : 0 ≤ κ)
    (ha : -1 ≤ a ∧ a ≤ 1) :
    (1-a)*Real.exp (κ*a) ≤ 2*(1-a^2)*Real.exp (κ*a) +
      2*Real.exp (-κ)*Real.exp (-κ*a) := by
  by_cases h : -(1/2:ℝ) ≤ a
  · have hp : 1-a ≤ 2*(1-a^2) := by
      nlinarith [mul_nonneg (show 0 ≤ 2*a+1 by linarith) (show 0 ≤ 1-a by linarith)]
    exact (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans
      (le_add_of_nonneg_right (by positivity))
  · have hex : Real.exp (κ*a) ≤ Real.exp (-κ)*Real.exp (-κ*a) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hκ (show 0 ≤ -1-2*a by linarith)]
    have hs : 0 ≤ 1-a^2 := by nlinarith [sq_nonneg (a+1), sq_nonneg (a-1)]
    calc
      _ ≤ 2*Real.exp (κ*a) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ ≤ 2*Real.exp (-κ)*Real.exp (-κ*a) := by nlinarith
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

private theorem scalar_flip (U : SU2) :
    scalar (su2CartanElement Real.pi * U) = -scalar U := by
  simp only [scalar,traceScore_flip,neg_neg]

/-- The one-link Ward identity bounds the normalized Wilson energy at every
nonnegative coupling. The denominator is retained in unnormalized form. -/
theorem integral_scaled_potential_le (κ : ℝ) (hκ : 0 ≤ κ) :
    κ*(∫ U : SU2, potential U*Real.exp (-κ*potential U)) ≤
      8*(∫ U : SU2, Real.exp (-κ*potential U)) := by
  let Z := ∫ U : SU2, Real.exp (κ*scalar U)
  let A := ∫ U : SU2, scalar U*Real.exp (κ*scalar U)
  let B := ∫ U : SU2, (1-scalar U^2)*Real.exp (κ*scalar U)
  let D := ∫ U : SU2, (1-scalar U)*Real.exp (κ*scalar U)
  have int {f : SU2 → ℝ} (hf : Continuous f) : Integrable f volume :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ hf
  have hZ : 0 ≤ Z := integral_nonneg (fun _ => (Real.exp_pos _).le)
  have hA : A ≤ Z := integral_mono (int (by fun_prop)) (int (by fun_prop))
    (fun U => mul_le_of_le_one_left (Real.exp_pos _).le (scalar_bounds U).2)
  have hw : κ*B-3*A=0 := by
    have h := ward κ
    have he (U : SU2) : (κ*(1-scalar U^2)-3*scalar U)*Real.exp (κ*scalar U) =
        κ*((1-scalar U^2)*Real.exp (κ*scalar U)) - 3*(scalar U*Real.exp (κ*scalar U)) := by ring
    simp_rw [he] at h
    rw [integral_sub (int (by fun_prop)) (int (by fun_prop)),
      integral_const_mul, integral_const_mul] at h
    exact h
  have hf : (∫ U : SU2, Real.exp (-κ*scalar U)) = Z := by
    have h := integral_mul_left_eq_self (μ := (volume : Measure SU2))
      (fun U => Real.exp (κ*scalar U)) (su2CartanElement Real.pi)
    simpa only [scalar_flip,mul_neg,neg_mul] using h
  have hD : D ≤ 2*B+2*Real.exp (-κ)*Z := by
    have h := integral_mono (int (by fun_prop)) (int (by fun_prop))
      (fun U => scalar_defect_le κ (scalar U) hκ (scalar_bounds U))
    rw [integral_add (int (by fun_prop)) (int (by fun_prop))] at h
    have he (U : SU2) : 2*(1-scalar U^2)*Real.exp (κ*scalar U) =
        2*((1-scalar U^2)*Real.exp (κ*scalar U)) := by ring
    simp_rw [he] at h
    rw [integral_const_mul,integral_const_mul,hf] at h
    exact h
  have hex : κ*Real.exp (-κ) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one κ).trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hD' : κ*D ≤ 8*Z := by
    have h := mul_le_mul_of_nonneg_left hD hκ
    have hh := mul_le_mul_of_nonneg_right hex hZ
    nlinarith
  have he (U : SU2) : Real.exp (-κ*potential U) = Real.exp (-κ)*Real.exp (κ*scalar U) := by
    rw [potential_eq,← Real.exp_add]
    congr 1
    ring
  have he' (U : SU2) : potential U*Real.exp (-κ*potential U) =
      Real.exp (-κ)*((1-scalar U)*Real.exp (κ*scalar U)) := by
    rw [he,potential_eq]
    ring
  simp_rw [he']
  rw [integral_const_mul]
  simp_rw [he]
  rw [integral_const_mul]
  calc
    _ = Real.exp (-κ)*(κ*D) := by dsimp [D]; ring
    _ ≤ Real.exp (-κ)*(8*Z) := mul_le_mul_of_nonneg_left hD' (Real.exp_pos _).le
    _ = _ := by dsimp [Z]; ring



/-- The exact normalized-Haar one-link Wilson partition function. -/
def laplace (κ : ℝ) : ℝ := ∫ U : SU2, Real.exp (-κ*potential U)

theorem laplace_pos (κ : ℝ) : 0 < laplace κ :=
  WilsonBlockElimination.partition_pos (volume : Measure SU2)
    ⟨fun U => Real.exp (-κ*potential U), by fun_prop⟩ (fun _ => Real.exp_pos _)

theorem hasDerivAt_laplace (κ : ℝ) :
    HasDerivAt laplace (-(∫ U : SU2, potential U*Real.exp (-κ*potential U))) κ := by
  have hd (t : ℝ) (U : SU2) :
      HasDerivAt (fun s : ℝ => Real.exp (-s*potential U))
        (-potential U*Real.exp (-t*potential U)) t := by
    convert (((hasDerivAt_id t).neg.mul_const (potential U)).exp) using 1 <;> try rfl
    all_goals simp; ring
  have h := Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous
    (volume : Measure SU2) (fun t U => Real.exp (-t*potential U))
    (fun t U => -potential U*Real.exp (-t*potential U))
    (by fun_prop) (by fun_prop) hd κ
  change HasDerivAt (fun t : ℝ => ∫ U : SU2, Real.exp (-t*potential U)) _ κ
  convert h using 1 <;> try rfl
  simp only [neg_mul,integral_neg]

/-- Haar integration has a uniform polynomial coupling-ratio bound. No
large-coupling asymptotic expansion or choice of coordinates is assumed. -/
theorem laplace_pow_monotone : MonotoneOn (fun κ : ℝ => κ^8*laplace κ) (Set.Ioi 0) := by
  have hd (κ : ℝ) : HasDerivAt (fun t : ℝ => t^8*laplace t)
      (κ^7*(8*laplace κ-κ*(∫ U : SU2, potential U*Real.exp (-κ*potential U)))) κ := by
    convert ((hasDerivAt_id κ).pow 8).mul (hasDerivAt_laplace κ) using 1 <;> try rfl
    all_goals norm_num; ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (0:ℝ))
    (fun κ _ => (hd κ).continuousAt.continuousWithinAt)
    (fun κ _ => (hd κ).hasDerivWithinAt)
  intro κ hκ
  have hk : 0 ≤ κ := (Set.mem_Ioi.mp (interior_subset hκ)).le
  exact mul_nonneg (pow_nonneg hk _) (sub_nonneg.mpr (integral_scaled_potential_le κ hk))

theorem laplace_le_ratio_pow_mul {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    laplace a ≤ (b/a)^8*laplace b := by
  have h := laplace_pow_monotone ha (ha.trans_le hab) hab
  rw [div_pow, div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos ha 8)).mpr
  simpa only [mul_comm] using h

end Thermal

/-- Insert one ambient link derivative in the correctly oriented plaquette.
For a reversed link the ambient derivative is its adjoint. -/
def holonomyInsertion (v : Fin 4 → SU2) (i : Fin 4) (u : SU2) : SU2 :=
  match i with
  | 0 => u * v 1 * star (v 2) * star (v 3)
  | 1 => v 0 * u * star (v 2) * star (v 3)
  | 2 => v 0 * v 1 * star u * star (v 3)
  | 3 => v 0 * v 1 * star (v 2) * star u

theorem holonomyInsertion_eq_holonomy_update (v : Fin 4 → SU2) (i : Fin 4) (u : SU2) :
    holonomyInsertion v i u = StrongCouplingCrossing.holonomy (Function.update v i u) := by
  fin_cases i <;> simp [holonomyInsertion, StrongCouplingCrossing.holonomy, Function.update]
  all_goals rfl

/-- The exact Wilson action score for the slots that move along explicit
rotation curves. The other slots have zero ambient derivative. -/
def holonomyScore (v u : Fin 4 → SU2) (moving : Finset (Fin 4)) : ℝ :=
  ∑ i ∈ moving, traceScore (holonomyInsertion v i (u i))

theorem continuous_holonomyInsertion (i : Fin 4) :
    Continuous (fun z : (Fin 4 → SU2) × SU2 ↦ holonomyInsertion z.1 i z.2) := by
  fin_cases i <;> simp only [holonomyInsertion] <;> fun_prop

theorem continuous_holonomyScore (moving : Finset (Fin 4)) :
    Continuous (fun z : (Fin 4 → SU2) × (Fin 4 → SU2) ↦ holonomyScore z.1 z.2 moving) := by
  change Continuous (fun z : (Fin 4 → SU2) × (Fin 4 → SU2) ↦
    ∑ i ∈ moving, traceScore (holonomyInsertion z.1 i (z.2 i)))
  refine continuous_finsetSum moving (fun i _ ↦ ?_)
  have hfst : Continuous (fun z : (Fin 4 → SU2) × (Fin 4 → SU2) ↦ z.1) := continuous_fst
  have hi : Continuous (fun z : (Fin 4 → SU2) × (Fin 4 → SU2) ↦ z.2 i) :=
    (continuous_apply i).comp continuous_snd
  have hpair : Continuous (fun z : (Fin 4 → SU2) × (Fin 4 → SU2) ↦ (z.1, z.2 i)) :=
    hfst.prodMk hi
  have hins : Continuous (fun z : (Fin 4 → SU2) × (Fin 4 → SU2) ↦
      holonomyInsertion z.1 i (z.2 i)) := by
    simpa only [Function.comp_def] using (continuous_holonomyInsertion i).comp hpair
  simpa only [Function.comp_def] using continuous_traceScore.comp hins

theorem abs_holonomyScore_le (v u : Fin 4 → SU2) (moving : Finset (Fin 4)) :
    |holonomyScore v u moving| ≤ moving.card := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_le_sum (s := moving) (fun i _ ↦ abs_traceScore_le _))

theorem hasDerivAt_holonomy_potential (v u : ℝ → Fin 4 → SU2)
    (moving : Finset (Fin 4)) (t : ℝ)
    (hd : ∀ i, HasDerivAt (fun s ↦ (v s i).val)
      (if i ∈ moving then (u t i).val else 0) t) :
    HasDerivAt (fun s ↦ potential (StrongCouplingCrossing.holonomy (v s)))
      (holonomyScore (v t) (u t) moving) t := by
  classical
  have h01 := hasDerivAt_matrix_mul (hd 0) (hd 1)
  have h012 := hasDerivAt_matrix_mul h01 (hd 2).star
  have h0123 := hasDerivAt_matrix_mul h012 (hd 3).star
  have hmat : HasDerivAt (fun s ↦ (StrongCouplingCrossing.holonomy (v s)).val)
      (∑ i ∈ moving, (holonomyInsertion (v t) i (u t i)).val) t := by
    apply h0123.congr_deriv
    rw [show (∑ i ∈ moving, (holonomyInsertion (v t) i (u t i)).val) =
      ∑ i : Fin 4, if i ∈ moving then (holonomyInsertion (v t) i (u t i)).val else 0 by
        simpa using (Finset.sum_ite_mem (Finset.univ : Finset (Fin 4)) moving
          (fun i : Fin 4 ↦ (holonomyInsertion (v t) i (u t i)).val)).symm]
    simp only [Fin.sum_univ_four]
    by_cases h0 : (0 : Fin 4) ∈ moving <;>
      by_cases h1 : (1 : Fin 4) ∈ moving <;>
      by_cases h2 : (2 : Fin 4) ∈ moving <;>
      by_cases h3 : (3 : Fin 4) ∈ moving <;>
      simp only [h0, h1, h2, h3, ↓reduceIte, holonomyInsertion, Submonoid.coe_mul,
        Matrix.specialUnitaryGroup.coe_star, mul_add, add_mul, zero_mul, mul_zero,
        add_zero, zero_add, star_zero]
  have htrace : HasDerivAt
      (fun s ↦ Matrix.trace (StrongCouplingCrossing.holonomy (v s)).val)
      (Matrix.trace (∑ i ∈ moving, (holonomyInsertion (v t) i (u t i)).val)) t := by
    exact HasDerivAt.fun_sum (fun i _ ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp hmat i) i)
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t htrace
  have h := (hasDerivAt_const t (1 : ℝ)).sub (hre.div_const 2)
  apply h.congr_deriv
  simp only [holonomyScore, traceScore, zero_sub, Matrix.trace_sum, Complex.reCLM_apply,
    Complex.re_sum, Finset.sum_neg_distrib, Finset.sum_div, neg_div]

/-- Differentiate one inserted score, retaining changes to both the ordinary
plaquette links and the inserted derivative. The latter is the contact term
when two boundary patches meet the same plaquette. -/
theorem hasDerivAt_traceScore_insertion (v u dv du : ℝ → Fin 4 → SU2)
    (moving : Finset (Fin 4)) (i : Fin 4) (t : ℝ)
    (hdv : ∀ j, HasDerivAt (fun s ↦ (v s j).val)
      (if j ∈ moving then (dv t j).val else 0) t)
    (hdu : HasDerivAt (fun s ↦ (u s i).val)
      (if i ∈ moving then (du t i).val else 0) t) :
    HasDerivAt (fun s ↦ traceScore (holonomyInsertion (v s) i (u s i)))
      (holonomyScore (Function.update (v t) i (u t i))
        (Function.update (dv t) i (du t i)) moving) t := by
  have hd : ∀ j, HasDerivAt (fun s ↦ ((Function.update (v s) i (u s i)) j).val)
      (if j ∈ moving then ((Function.update (dv t) i (du t i)) j).val else 0) t := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [Function.update_self] using hdu
    · simpa only [Function.update_of_ne hji] using hdv j
  have h := (hasDerivAt_holonomy_potential
    (fun s ↦ Function.update (v s) i (u s i))
    (fun s ↦ Function.update (dv s) i (du s i)) moving t hd).fun_sub
      (hasDerivAt_const t (1 : ℝ))
  simpa only [traceScore_eq_potential_sub_one, holonomyInsertion_eq_holonomy_update, sub_zero] using h

/-- The mixed action derivative on one plaquette. The inserted first
derivative also changes when the two rotations act on the same slot. -/
def holonomyContact (v u dv du : Fin 4 → SU2) (S T : Finset (Fin 4)) : ℝ :=
  ∑ i ∈ S, holonomyScore (Function.update v i (u i))
    (Function.update dv i (du i)) T

theorem continuous_holonomyContact (S T : Finset (Fin 4)) :
    Continuous (fun z : ((Fin 4 → SU2) × (Fin 4 → SU2)) ×
      ((Fin 4 → SU2) × (Fin 4 → SU2)) ↦
        holonomyContact z.1.1 z.1.2 z.2.1 z.2.2 S T) := by
  apply continuous_finsetSum
  intro i _
  have hv : Continuous (fun z : ((Fin 4 → SU2) × (Fin 4 → SU2)) ×
      ((Fin 4 → SU2) × (Fin 4 → SU2)) ↦ Function.update z.1.1 i (z.1.2 i)) := by
    apply continuous_pi
    intro j
    by_cases h : j = i
    · subst j
      simp only [Function.update_self]
      fun_prop
    · simp only [Function.update_of_ne h]
      fun_prop
  have hd : Continuous (fun z : ((Fin 4 → SU2) × (Fin 4 → SU2)) ×
      ((Fin 4 → SU2) × (Fin 4 → SU2)) ↦ Function.update z.2.1 i (z.2.2 i)) := by
    apply continuous_pi
    intro j
    by_cases h : j = i
    · subst j
      simp only [Function.update_self]
      fun_prop
    · simp only [Function.update_of_ne h]
      fun_prop
  simpa only [Function.comp_def] using (continuous_holonomyScore T).comp (hv.prodMk hd)

theorem abs_holonomyContact_le (v u dv du : Fin 4 → SU2) (S T : Finset (Fin 4)) :
    |holonomyContact v u dv du S T| ≤ (S.card : ℝ) * T.card := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (s := S) (fun i _ ↦ abs_holonomyScore_le _ _ T))

@[simp] theorem holonomyContact_empty (v u dv du : Fin 4 → SU2) (S : Finset (Fin 4)) :
    holonomyContact v u dv du S ∅ = 0 := by
  simp [holonomyContact, holonomyScore]

theorem hasDerivAt_holonomyScore (v u dv du : ℝ → Fin 4 → SU2)
    (S T : Finset (Fin 4)) (t : ℝ)
    (hdv : ∀ j, HasDerivAt (fun s ↦ (v s j).val)
      (if j ∈ T then (dv t j).val else 0) t)
    (hdu : ∀ i ∈ S, HasDerivAt (fun s ↦ (u s i).val)
      (if i ∈ T then (du t i).val else 0) t) :
    HasDerivAt (fun s ↦ holonomyScore (v s) (u s) S)
      (holonomyContact (v t) (u t) (dv t) (du t) S T) t := by
  exact HasDerivAt.fun_sum (fun i hi ↦
    hasDerivAt_traceScore_insertion v u dv du T i t hdv (hdu i hi))

/-- The ordered third action contact. The four new slot fields are the
derivatives of the four fields in `holonomyContact`; coincident slots retain
the order of the inserted group factors. -/
def holonomyThirdContact (v a b c dv da db dc : Fin 4 → SU2)
    (S T V : Finset (Fin 4)) : ℝ :=
  ∑ i ∈ S, holonomyContact (Function.update v i (a i))
    (Function.update b i (c i)) (Function.update dv i (da i))
    (Function.update db i (dc i)) T V

theorem continuous_holonomyThirdContact {Y : Type*} [TopologicalSpace Y]
    (v a b c dv da db dc : Y → Fin 4 → SU2) (S T V : Finset (Fin 4))
    (hv : Continuous v) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hdv : Continuous dv) (hda : Continuous da) (hdb : Continuous db) (hdc : Continuous dc) :
    Continuous (fun y ↦ holonomyThirdContact (v y) (a y) (b y) (c y)
      (dv y) (da y) (db y) (dc y) S T V) := by
  unfold holonomyThirdContact
  apply continuous_finsetSum
  intro i _
  simpa only [Function.comp_def] using (continuous_holonomyContact T V).comp
    (((hv.update i ((continuous_apply i).comp ha)).prodMk
      (hb.update i ((continuous_apply i).comp hc))).prodMk
      ((hdv.update i ((continuous_apply i).comp hda)).prodMk
        (hdb.update i ((continuous_apply i).comp hdc))))

theorem abs_holonomyThirdContact_le (v a b c dv da db dc : Fin 4 → SU2)
    (S T V : Finset (Fin 4)) :
    |holonomyThirdContact v a b c dv da db dc S T V| ≤
      (S.card : ℝ) * T.card * V.card := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_assoc] using
    Finset.sum_le_sum (s := S) (fun i _ ↦ abs_holonomyContact_le _ _ _ _ T V)

/-- Differentiate the complete ordered second contact, including changes to
both inserted derivatives when patches act on the same link. -/
theorem hasDerivAt_holonomyContact (v a b c dv da db dc : ℝ → Fin 4 → SU2)
    (S T V : Finset (Fin 4)) (t : ℝ)
    (hv : ∀ j, HasDerivAt (fun s ↦ (v s j).val)
      (if j ∈ V then (dv t j).val else 0) t)
    (ha : ∀ i ∈ S, HasDerivAt (fun s ↦ (a s i).val)
      (if i ∈ V then (da t i).val else 0) t)
    (hb : ∀ j ∈ T, HasDerivAt (fun s ↦ (b s j).val)
      (if j ∈ V then (db t j).val else 0) t)
    (hc : ∀ i ∈ S, HasDerivAt (fun s ↦ (c s i).val)
      (if i ∈ V then (dc t i).val else 0) t) :
    HasDerivAt (fun s ↦ holonomyContact (v s) (a s) (b s) (c s) S T)
      (holonomyThirdContact (v t) (a t) (b t) (c t)
        (dv t) (da t) (db t) (dc t) S T V) t := by
  apply HasDerivAt.fun_sum
  intro i hi
  apply hasDerivAt_holonomyScore
  · intro j
    by_cases hji : j = i
    · subst j
      simpa only [Function.update_self] using ha i hi
    · simpa only [Function.update_of_ne hji] using hv j
  · intro j hj
    by_cases hji : j = i
    · subst j
      simpa only [Function.update_self] using hc i hi
    · simpa only [Function.update_of_ne hji] using hb j hj

theorem continuous_plaquetteHolonomy (p : BlockPlaquette) :
    Continuous (fun U : BlockLinkField => plaquetteHolonomy U p) := by
  unfold plaquetteHolonomy
  fun_prop

theorem continuous_plaquettePotential (p : BlockPlaquette) :
    Continuous (fun U : BlockLinkField => plaquettePotential U p) :=
  potential.continuous.comp (continuous_plaquetteHolonomy p)

theorem continuous_wilsonAction (β : ℝ) : Continuous (wilsonAction β) := by
  unfold wilsonAction
  have h := continuous_finsetSum (Finset.univ : Finset BlockPlaquette)
    (fun p _ => continuous_plaquettePotential p)
  have hβ := h.const_mul β
  exact hβ

theorem continuous_assembleField :
    Continuous (fun p : BoundaryField × InternalField => assembleField p.1 p.2) := by
  apply continuous_pi
  intro e
  by_cases he : e.IsBoundary <;> simp only [assembleField, he, ↓reduceDIte] <;> fun_prop

/-- Wilson density on all 216 links, before any elimination. -/
def fullDensity (β : ℝ) : C(BlockLinkField, ℝ) :=
  ⟨fun U => Real.exp (-wilsonAction β U), (continuous_wilsonAction β).neg.rexp⟩

theorem fullDensity_pos (β : ℝ) (U : BlockLinkField) : 0 < fullDensity β U := Real.exp_pos _

/-- The same density in the boundary/internal coordinates of the pilot. -/
def density (β : ℝ) : C(BoundaryField × InternalField, ℝ) :=
  ⟨fun p => fullDensity β (assembleField p.1 p.2),
    (fullDensity β).continuous.comp continuous_assembleField⟩

theorem density_pos (β : ℝ) (p : BoundaryField × InternalField) : 0 < density β p :=
  fullDensity_pos β _

/-- Splitting the actual link variables into the two complementary subtypes
preserves their product Haar measure. -/
theorem measurePreserving_assembleField :
    MeasurePreserving (fun p : BoundaryField × InternalField => assembleField p.1 p.2)
      (volume.prod volume) (volume : Measure BlockLinkField) := by
  exact (volume_preserving_piEquivPiSubtypeProd (fun _ : BlockLink => SU2)
    BlockLink.IsBoundary).symm

theorem integral_assembleField (F : BlockLinkField → ℝ) :
    (∫ p : BoundaryField × InternalField, F (assembleField p.1 p.2) ∂volume.prod volume) =
      ∫ U : BlockLinkField, F U :=
  (volume_preserving_piEquivPiSubtypeProd (fun _ : BlockLink => SU2)
    BlockLink.IsBoundary).symm.integral_comp' F

/-- The previously defined fixed-boundary partition function is exactly the
continuous boundary weight; it is not a new or approximate partition function. -/
theorem blockPartition_eq_marginal (β : ℝ) (V : BoundaryField) :
    blockPartition β V = marginal (volume : Measure InternalField) (density β) V := rfl

theorem blockPartition_pos (β : ℝ) (V : BoundaryField) : 0 < blockPartition β V :=
  marginal_pos volume (density β) (density_pos β) V

theorem continuous_blockPartition (β : ℝ) : Continuous (blockPartition β) :=
  (marginal (volume : Measure InternalField) (density β)).continuous

theorem continuous_effectiveBlockAction (β : ℝ) : Continuous (effectiveBlockAction β) :=
  ((continuous_blockPartition β).log (fun V => (blockPartition_pos β V).ne')).neg

/-- A continuous full-field observable in the split coordinates. -/
def splitObservable (F : C(BlockLinkField, ℝ)) : C(BoundaryField × InternalField, ℝ) :=
  ⟨fun p => F (assembleField p.1 p.2), F.continuous.comp continuous_assembleField⟩

theorem expectation_split (β : ℝ) (F : C(BlockLinkField, ℝ)) :
    expectation (volume.prod volume) (density β) (splitObservable F) =
      expectation (volume : Measure BlockLinkField) (fullDensity β) F := by
  unfold expectation
  change (∫ p, (fullDensity β * F) (assembleField p.1 p.2) ∂volume.prod volume) /
    (∫ p, fullDensity β (assembleField p.1 p.2) ∂volume.prod volume) = _
  rw [integral_assembleField, integral_assembleField]
  rfl

/-- Exact one-marked transport from the original SU(2) Wilson integral. -/
theorem expectation_project (β : ℝ) (F : C(BlockLinkField, ℝ)) :
    expectation (volume : Measure BoundaryField) (marginal volume (density β))
      (project volume (density β) (density_pos β) (splitObservable F)) =
      expectation (volume : Measure BlockLinkField) (fullDensity β) F := by
  rw [WilsonBlockElimination.expectation_project, expectation_split]

/-- Exact two-marked transport on the actual SU(2) block, including the full
conditional-covariance remainder. -/
theorem covariance_transport (β : ℝ) (F G : C(BlockLinkField, ℝ)) :
    covariance (volume : Measure BlockLinkField) (fullDensity β) F G =
      covariance (volume : Measure BoundaryField) (marginal volume (density β))
        (project volume (density β) (density_pos β) (splitObservable F))
        (project volume (density β) (density_pos β) (splitObservable G)) +
      expectation (volume : Measure BoundaryField) (marginal volume (density β))
        (fiberCovariance volume (density β) (density_pos β) (splitObservable F) (splitObservable G)) := by
  have h := covariance_decomposition volume volume (density β) (density_pos β)
    (splitObservable F) (splitObservable G)
  have hmul : splitObservable F * splitObservable G = splitObservable (F * G) := rfl
  simpa only [covariance, hmul, expectation_split] using h

/-- An explicit local gauge-invariant Wilson observable. -/
def plaquetteObservable (p : BlockPlaquette) : C(BlockLinkField, ℝ) :=
  ⟨fun U => plaquettePotential U p, continuous_plaquettePotential p⟩

theorem plaquetteObservable_gaugeAct (p : BlockPlaquette) (g : BlockGaugeTransform)
    (U : BlockLinkField) : plaquetteObservable p (gaugeAct g U) = plaquetteObservable p U :=
  plaquettePotential_gaugeAct g U p

#print axioms potential_bounds
#print axioms abs_holonomyScore_le
#print axioms hasDerivAt_holonomy_potential
#print axioms hasDerivAt_traceScore_insertion
#print axioms hasDerivAt_holonomyScore
#print axioms measurePreserving_assembleField
#print axioms blockPartition_pos
#print axioms continuous_effectiveBlockAction
#print axioms expectation_project
#print axioms covariance_transport

end Mettapedia.QuantumTheory.YangMills.SU2WilsonBlockIntegration
