import Mettapedia.ProbabilityTheory.GaussianGaugeSections
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Local Gaussian boundary costs

Compare a positive definite precision with a change bounded by a list
of squared linear observations. Each observation is tested only against
the original energy. This gives bounds for two integrals over the same
frozen variables, with a single reference normalization. In particular
the constants do not count the other degrees of freedom of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Matrix
open scoped ENNReal

namespace Mettapedia.ProbabilityTheory.GaussianSections

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℝ}

lemma rank_one_det (hH : H.PosDef) (v : ι → ℝ) :
    (H + vecMulVec v v).det = H.det * (1 + v ⬝ᵥ (H⁻¹ *ᵥ v)) := by
  rw [vecMulVec_eq Unit, det_add_replicateCol_mul_replicateRow
    (isUnit_iff_ne_zero.mpr hH.det_pos.ne')]
  congr 1
  rw [det_unique]
  simp [Matrix.mul_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

omit [DecidableEq ι] in
lemma rank_one_apply (v x : ι → ℝ) :
    x ⬝ᵥ ((H + vecMulVec v v) *ᵥ x) = x ⬝ᵥ (H *ᵥ x) + (v ⬝ᵥ x)^2 := by
  rw [add_mulVec, dotProduct_add, vecMulVec_mulVec, dotProduct_smul,
    dotProduct_comm x v, sq]
  rfl

lemma rank_one_log (hH : H.PosDef) {v : ι → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (ht : ∀ x, (v ⬝ᵥ x)^2 ≤ a * (x ⬝ᵥ (H *ᵥ x))) :
    (H + vecMulVec v v).PosDef ∧
      Real.log (H + vecMulVec v v).det ≤ Real.log H.det + Real.log (1 + a) := by
  have hh : (H + vecMulVec v v).PosDef :=
    hH.add_posSemidef (by simpa using posSemidef_vecMulVec_self_star v)
  refine ⟨hh, ?_⟩
  rw [← Real.log_mul hH.det_pos.ne' (by positivity)]
  apply Real.log_le_log hh.det_pos
  rw [rank_one_det hH]
  apply mul_le_mul_of_nonneg_left _ hH.det_pos.le
  apply add_le_add_right
  have hx := ht (H⁻¹ *ᵥ v)
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),
    one_mulVec, dotProduct_comm (H⁻¹ *ᵥ v) v] at hx
  by_contra! h
  nlinarith [mul_lt_mul_of_pos_right h (ha.trans_lt h)]

/-- The extra observation costs are measured in the original metric,
including when they are linearly dependent. -/
theorem observation_cost (hH : H.PosDef) (S : Finset J) (v : J → ι → ℝ) (a : J → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i)
    (ht : ∀ i ∈ S, ∀ x, (v i ⬝ᵥ x)^2 ≤ a i * (x ⬝ᵥ (H *ᵥ x))) :
    let G := H + ∑ i ∈ S, vecMulVec (v i) (v i)
    G.PosDef ∧ Real.log G.det ≤ Real.log H.det + ∑ i ∈ S, Real.log (1 + a i) ∧
      ∀ x, x ⬝ᵥ (G *ᵥ x) = x ⬝ᵥ (H *ᵥ x) + ∑ i ∈ S, (v i ⬝ᵥ x)^2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hH]
  | @insert j S hj ih =>
    let G := H + ∑ i ∈ S, vecMulVec (v i) (v i)
    have sub := Finset.subset_insert j S
    obtain ⟨hg, hd, he⟩ := ih (fun i hi => ha i (sub hi)) (fun i hi => ht i (sub hi))
    have hj0 := ha j (Finset.mem_insert_self _ _)
    have ht' (x : ι → ℝ) : (v j ⬝ᵥ x)^2 ≤ a j * (x ⬝ᵥ (G *ᵥ x)) := by
      refine (ht j (Finset.mem_insert_self _ _) x).trans (mul_le_mul_of_nonneg_left ?_ hj0)
      rw [he x]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    obtain ⟨hp, hl⟩ := rank_one_log hg hj0 ht'
    have hm : H + ∑ i ∈ insert j S, vecMulVec (v i) (v i) =
        G + vecMulVec (v j) (v j) := by
      rw [Finset.sum_insert hj]
      unfold G
      abel
    rw [hm]
    simp only [G, Finset.sum_insert hj]
    exact ⟨hp, by linarith, fun x => by rw [rank_one_apply, he x]; ring⟩

open GaugeIntegration GaugeIntegration.Forest

variable (μ : Measure ℝ) [μ.IsAddHaarMeasure]

/-- Comparison with an integral that only needs an upper bound on paired
energy increments around one point. No Hessian for the second cost is required. -/
theorem boundary_mass (hH : H.PosDef) (u : ι → ℝ) (e m : ℝ)
    (floor : ∀ x, m ≤ energy H u e x)
    (S : Finset J) (v : J → ι → ℝ) (a : J → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i)
    (ht : ∀ i ∈ S, ∀ x, (v i ⬝ᵥ x)^2 ≤ a i * (x ⬝ᵥ (H *ᵥ x)))
    (Q : (ι → ℝ) → ℝ) (hQ : Measurable Q) (z : ι → ℝ)
    (pair : ∀ x, Q (z+x) + Q (z-x) ≤ x ⬝ᵥ (H *ᵥ x) + ∑ i ∈ S, (v i ⬝ᵥ x)^2) :
    (∫⁻ x, weight (energy H u e x) ∂law μ ι) ≤
      weight (m - (∑ i ∈ S, Real.log (1 + a i)) / 2) * ∫⁻ x, weight (Q x) ∂law μ ι := by
  let G := H + ∑ i ∈ S, vecMulVec (v i) (v i)
  obtain ⟨hg, hd, he⟩ := observation_cost hH S v a ha ht
  have hh : ENNReal.ofReal (mass μ G) ≤ ∫⁻ x, weight (Q x) ∂law μ ι := by
    refine (one_mul _).symm.le.trans (paired μ hg _ (measurable_weight.comp hQ) z 1 ?_)
    intro x
    rw [one_mul]
    apply weight_pair
    rw [kinetic, he, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact pair x
  have hm : m ≤ minimum H u e := by
    obtain ⟨x,hx⟩ := (isLeast hH u e).1
    exact hx ▸ floor x
  have hmass := ENNReal.ofReal_le_ofReal (mass_le μ hg hH hd)
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le] at hmass
  rw [show (∫⁻ x, weight (energy H u e x) ∂law μ ι) = _ from affine μ hH u e]
  refine (mul_le_mul' hmass (weight_le hm)).trans ?_
  rw [sub_eq_add_neg, weight_add, weight, weight, neg_neg, mul_comm, mul_assoc]
  gcongr

variable {A U : Type*} [Fintype A] [Fintype U] [DecidableEq U]

/-- At each frozen vector one can test the action at just one point, as
long as the active second difference there is controlled. The trial point
can depend arbitrarily on the frozen vector. -/
theorem frozen_trial {P : Matrix U U ℝ} (hP : P.PosDef)
    (Q : (A ⊕ U → ℝ) → ℝ) (hQ : Measurable Q)
    (T : (A → ℝ) → ℝ≥0∞) (ε : ℝ)
    (ht : ∀ x, T x ≠ 0 → ∃ z,
      T x ≤ weight (-ε) * (ENNReal.ofReal (mass μ P) * weight (Q (join x z))) ∧
      ∀ y, Q (join x (z+y)) + Q (join x (z-y)) ≤
        2 * Q (join x z) + y ⬝ᵥ (P *ᵥ y)) :
    (∫⁻ x, T x ∂law μ A) ≤ weight (-ε) * ∫⁻ w, weight (Q w) ∂law μ (A ⊕ U) := by
  have hw : Measurable (fun z => weight (Q z)) := measurable_weight.comp hQ
  rw [← one_mul (∫⁻ x, T x ∂law μ A), show weight (-ε) = ENNReal.ofReal (Real.exp ε) by
    simp [weight]]
  refine frozen μ hw (one_mul _) ε ?_
  intro x hx
  obtain ⟨z, hb, h⟩ := ht x hx
  refine hb.trans (mul_le_mul_right ?_ _)
  rw [mul_comm]
  have hm : Measurable (join (B := U) x) := by
    apply measurable_pi_lambda
    rintro (a | b)
    · exact measurable_const
    · exact measurable_pi_apply b
  refine paired μ hP _ (hw.comp hm) z _ ?_
  intro y
  rw [← weight_add]
  apply weight_pair
  rw [kinetic, mul_add, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact h y

variable [DecidableEq A]

/-- Two bounds on one exterior measure. The scalar term in the filled
energy is chosen so that its minimum is zero. Its integral is the common
reference factor. The correction at a frozen point need only be compared
with the change of energy at its particular trial vector. -/
theorem exterior_bounds {P : Matrix U U ℝ} (hP : P.PosDef)
    {M : Matrix (A ⊕ U) (A ⊕ U) ℝ} (hM : M.PosDef) (u : A ⊕ U → ℝ) (e m : ℝ)
    (floor : ∀ x, m ≤ energy M u e x)
    (S : Finset J) (v : J → A ⊕ U → ℝ) (a : J → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i)
    (ht : ∀ i ∈ S, ∀ x, (v i ⬝ᵥ x)^2 ≤ a i * (x ⬝ᵥ (M *ᵥ x)))
    (Q : (A ⊕ U → ℝ) → ℝ) (hQ : Measurable Q) (w : A ⊕ U → ℝ)
    (pair : ∀ x, Q (w+x) + Q (w-x) ≤ x ⬝ᵥ (M *ᵥ x) + ∑ i ∈ S, (v i ⬝ᵥ x)^2)
    (T : (A → ℝ) → ℝ≥0∞) (Jin : (A → ℝ) → ℝ) (out ε δ : ℝ)
    (test : ∀ x, T x ≠ 0 → ∃ z,
      T x ≤ weight (-ε) * (ENNReal.ofReal (mass μ P) * weight (energy M u e (join x z))) ∧
      Q (join x z) + out ≤ energy M u e (join x z) + Jin x + δ ∧
      ∀ y, let k := join 0 y
           k ⬝ᵥ (M *ᵥ k) ≤ y ⬝ᵥ (P *ᵥ y) ∧
             Q (join x (z+y)) + Q (join x (z-y)) ≤ 2 * Q (join x z) + y ⬝ᵥ (P *ᵥ y)) :
    let Z := ∫⁻ y, weight (Q y) ∂law μ (A ⊕ U)
    (∫⁻ x, T x ∂law μ A) ≤ weight (m - ε - (∑ i ∈ S, Real.log (1 + a i)) / 2) * Z ∧
      (∫⁻ x, T x * weight (Jin x) ∂law μ A) ≤ weight (out - ε - δ) * Z := by
  constructor
  · have htrial (x : A → ℝ) (hx : T x ≠ 0) := test x hx
    refine (frozen_trial μ hP (energy M u e) (continuous_energy _ _ _).measurable T ε
      (fun x hx => ?_)).trans ?_
    · obtain ⟨z,h,_,hy⟩ := htrial x hx
      refine ⟨z,h, fun y => ?_⟩
      have hp : join x (z+y) = join x z + join 0 y := by
        ext (i | j) <;> simp [join]
      have hm : join x (z-y) = join x z - join 0 y := by
        ext (i | j) <;> simp [join]
      rw [hp, hm, symmetric_energy, kinetic, mul_add, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact add_le_add_right (hy y).1 _
    · have h := boundary_mass μ hM u e m floor S v a ha ht Q hQ w pair
      refine (mul_le_mul_right h _).trans ?_
      rw [← mul_assoc, ← weight_add, neg_add_eq_sub]
      exact le_of_eq (by congr 2; ring)
  · rw [show out - ε - δ = -(ε + δ - out) by ring]
    refine frozen_trial μ hP Q hQ _ _ (fun x hx => ?_)
    obtain ⟨z,h,hj,hy⟩ := test x (left_ne_zero_of_mul hx)
    refine ⟨z, (mul_le_mul_left h _).trans ?_, fun y => (hy y).2⟩
    rw [mul_assoc, mul_assoc, ← weight_add, mul_left_comm (weight (-ε)),
      mul_left_comm (weight (-(ε + δ - out))), ← weight_add, ← weight_add]
    exact mul_le_mul_right (weight_le (by linarith)) _

end Mettapedia.ProbabilityTheory.GaussianSections
