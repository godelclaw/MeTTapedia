import Mettapedia.QuantumTheory.YangMills.WilsonCoherentConcentration
import Mettapedia.Analysis.GridInterpolation

/-!
# Signed perturbations of a normalized Wilson integral

Use a nonnegative auxiliary observable G to control the centered exponential
moment of a possibly signed perturbation F. The application takes G to be
the squared gradient in Gaussian coordinates. Both variance estimates must
hold under the same interpolated measure, including its normalization.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory
namespace Mettapedia.QuantumTheory.YangMills.WilsonSignedResponse

open WilsonBlockElimination WilsonCoherentConcentration

section Tilt
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ]

lemma hasDerivAt_mark (W F G : C(X, ℝ)) (hW : ∀ x, 0 < W x) (t : ℝ) :
    HasDerivAt (fun s => expectation μ (tiltWeight W F s) G)
      (covariance μ (tiltWeight W F t) G F) t := by
  have hc : Continuous (fun p : ℝ × X => tiltWeight W F p.1 p.2) := by
    simp only [tiltWeight, ContinuousMap.coe_mk]
    fun_prop
  have hd (s : ℝ) (x : X) : HasDerivAt (fun u => tiltWeight W F u x)
      (-(-1 : ℝ) * (tiltWeight W F s x * F x)) s := by
    convert! (((hasDerivAt_id s).mul_const (F x)).exp).const_mul (W x) using 1
    simp only [tiltWeight, ContinuousMap.coe_mk, id_eq]
    ring
  have h := WilsonBoundaryResponse.hasDerivAt_expectation μ (-1)
    (tiltWeight W F) (fun _ => F) (fun _ => G) (fun _ => 0) hc
    (F.continuous.comp continuous_snd) (G.continuous.comp continuous_snd)
    continuous_const hd (fun s x => hasDerivAt_const s (G x)) t
    (tiltWeight_pos W F hW t)
  simpa only [expectation_zero, neg_one_mul, zero_sub, neg_neg] using h

/-- Gronwall for an auxiliary mark whose derivative is a mixed covariance. -/
theorem mark_le (W F G : C(X, ℝ)) (hW : ∀ x, 0 < W x)
    {c T : ℝ} (hT : 0 ≤ T)
    (hcov : ∀ s ∈ Set.Icc 0 T, covariance μ (tiltWeight W F s) G F ≤
      c * expectation μ (tiltWeight W F s) G) :
    expectation μ (tiltWeight W F T) G ≤ Real.exp (c*T) * expectation μ W G := by
  let M := fun s => expectation μ (tiltWeight W F s) G
  let Y := fun s => M s * Real.exp (-c*s)
  have hd (s : ℝ) : HasDerivAt Y
      ((covariance μ (tiltWeight W F s) G F - c * M s) * Real.exp (-c*s)) s := by
    convert! (hasDerivAt_mark μ W F G hW s).mul
      (((hasDerivAt_id s).const_mul (-c)).exp) using 1
    dsimp only [Y, M, id_eq]
    ring
  have hm : AntitoneOn Y (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).hasDerivWithinAt)
      (fun s hs => mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hcov s (interior_subset hs))) (Real.exp_pos _).le)
  have h := hm (by exact ⟨le_rfl, hT⟩) (by exact ⟨hT, le_rfl⟩) hT
  change M T * Real.exp (-c*T) ≤ M 0 * Real.exp (-c*0) at h
  simp only [mul_zero, Real.exp_zero, mul_one, M, tiltWeight_zero] at h
  have hh := (le_div_iff₀ (Real.exp_pos (-c*T))).mpr h
  rwa [neg_mul, Real.exp_neg, div_inv_eq_mul, mul_comm] at hh

/-- A signed score needs no pointwise upper bound if it and its auxiliary
energy obey these two variance bounds along the tilt. -/
theorem centered_log_le (W F G : C(X, ℝ)) (hW : ∀ x, 0 < W x) (hG : ∀ x, 0 ≤ G x)
    {a b T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : 0 ≤ T)
    (hF : ∀ s ∈ Set.Icc 0 T, covariance μ (tiltWeight W F s) F F ≤
      a * expectation μ (tiltWeight W F s) G)
    (hV : ∀ s ∈ Set.Icc 0 T, covariance μ (tiltWeight W F s) G G ≤
      a * b^2 * expectation μ (tiltWeight W F s) G) :
    tiltLogMoment μ W F T - T * expectation μ W F ≤
      T^2 / 2 * a * Real.exp (a*b*T) * expectation μ W G := by
  have hm := expectation_nonneg μ W G hW hG
  have hc (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      covariance μ (tiltWeight W F s) G F ≤
        a*b * expectation μ (tiltWeight W F s) G := by
    have hw := tiltWeight_pos W F hW s
    have hg := expectation_nonneg μ _ G hw hG
    have h := (covariance_sq_le μ _ G F hw).trans
      (mul_le_mul (hV s hs) (hF s hs) (covariance_self_nonneg μ _ F hw) (by positivity))
    have lhs := mul_nonneg (mul_nonneg ha hb) hg
    nlinarith only [lhs, h]
  let B := a * Real.exp (a*b*T) * expectation μ W G
  have hv (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      covariance μ (tiltWeight W F s) F F ≤ B := by
    have h := mark_le μ W F G hW hs.1
      (fun r hr => hc r ⟨hr.1, hr.2.trans hs.2⟩)
    dsimp only [B]
    rw [mul_assoc]
    exact (hF s hs).trans (mul_le_mul_of_nonneg_left (h.trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hs.2 (mul_nonneg ha hb))) hm)) ha)
  have hmean (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      expectation μ (tiltWeight W F s) F - expectation μ W F ≤ B * s := by
    have h := (convex_Icc (0 : ℝ) T).image_sub_le_mul_sub_of_deriv_le
      (fun r _ => (hasDerivAt_tiltMean μ W F hW r).continuousAt.continuousWithinAt)
      (fun r _ => (hasDerivAt_tiltMean μ W F hW r).differentiableAt.differentiableWithinAt)
      (fun r hr => by
        rw [(hasDerivAt_tiltMean μ W F hW r).deriv]
        exact hv r (interior_subset hr))
      0 (by exact ⟨le_rfl, hT⟩) s hs hs.1
    simpa only [tiltWeight_zero, sub_zero] using h
  let Y := fun s => tiltLogMoment μ W F s - s * expectation μ W F - B * s^2 / 2
  have hd (s : ℝ) : HasDerivAt Y
      (expectation μ (tiltWeight W F s) F - expectation μ W F - B * s) s := by
    convert! ((hasDerivAt_tiltLogMoment μ W F hW s).sub
      ((hasDerivAt_id s).mul_const (expectation μ W F))).sub
      ((((hasDerivAt_id s).pow 2).const_mul B).div_const 2) using 1
    simp only [id_eq]
    ring
  have hY : AntitoneOn Y (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).hasDerivWithinAt)
      (fun s hs => sub_nonpos.mpr (hmean s (interior_subset hs)))
  have hh := hY (by exact ⟨le_rfl, hT⟩) (by exact ⟨hT, le_rfl⟩) hT
  simp only [Y, B, tiltLogMoment_zero, zero_mul, sub_zero] at hh
  linarith only [hh]

end Tilt

open Finset

/-- A signed second response at every bounded field direction pays the whole
absolute row, with the largest requested spatial weight. -/
theorem weighted_row {ι : Type*} [Fintype ι] {r w : ι → ℝ} {B M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ i, w i ≤ M)
    (h : ∀ v : ι → ℝ, (∀ i, |v i| ≤ 1) → |∑ i, r i * v i| ≤ B) :
    ∑ i, w i * |r i| ≤ M * B := by
  let v := fun i => if 0 ≤ r i then (1:ℝ) else -1
  have he (i) : r i * v i = |r i| := by
    dsimp [v]
    split <;> rename_i hh
    · simp [abs_of_nonneg hh]
    · simp [abs_of_neg (not_le.mp hh)]
  have hs := h v (by intro i; unfold v; split <;> norm_num)
  simp_rw [he] at hs
  calc
    _ ≤ ∑ i, M * |r i| := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hw i) (abs_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hs) hM

/-- Coefficient recovery on the positive coupling window. The inputs are a
polynomial for a signed sum of placements and an error bound for that sum.
The selected coupling is common to all placements. -/
theorem large_row {ι : Type*} (s : Finset ι) (D : ℝ → ι → ℝ)
    {n : ℕ} (hn : 0 < n) {p : Polynomial ℝ} (hp : p.natDegree ≤ n)
    {h B ε : ℝ} (hh : 0 < h) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (herr : ∀ u ∈ Set.Icc (1/2 : ℝ) 1, |p.eval u - ∑ i ∈ s, D (u*h) i| ≤ ε)
    (hk : (B + ε) * (8 * Real.exp 1) ^ n < |p.coeff 2|) :
    ∃ g ∈ Set.Icc (h/2) h, B < ∑ i ∈ s, |D g i| := by
  obtain ⟨i, hi, hlt⟩ := Mettapedia.Analysis.GridInterpolation.exists_large hn hp
    (f := fun u => ∑ j ∈ s, D (u*h) j) hB hε herr hk
  obtain ⟨hl,hu⟩ := Mettapedia.Analysis.GridInterpolation.node_mem hn hi
  refine ⟨_, ⟨?_, ?_⟩, hlt.trans_le (abs_sum_le_sum_abs _ _)⟩
  · linarith only [mul_le_mul_of_nonneg_right hl hh.le]
  · exact mul_le_of_le_one_left hh.le hu

section Gram
open scoped RealInnerProductSpace
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- Schur's estimate in the space of contractions. Taking E to be a
Hilbert-Schmidt space allows products of two propagators to be summed
together, even when either single absolute row grows with the side. -/
theorem gram_sum (v : ι → E) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, ∑ j, |⟪v i, v j⟫| ≤ B) (x : E) :
    ∑ i, ⟪v i, x⟫ ^ 2 ≤ B * ‖x‖^2 := by
  let a := fun i => ⟪v i, x⟫
  let y := ∑ i, a i • v i
  let s := ∑ i, a i ^ 2
  have hp (i j : ι) :
      ⟪a i • v i, a j • v j⟫ ≤
      (a i ^ 2 * |⟪v i, v j⟫| + a j ^ 2 * |⟪v j, v i⟫|) / 2 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (v j)]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    have huv : 2 * |a i| * |a j| ≤ a i ^ 2 + a j ^ 2 := by
      nlinarith [sq_nonneg (|a i| - |a j|), sq_abs (a i), sq_abs (a j)]
    linarith only [mul_le_mul_of_nonneg_right huv (abs_nonneg ⟪v j, v i⟫)]
  have hs : ∑ i, ∑ j, a i ^ 2 * |⟪v i, v j⟫| ≤ s * B := by
    unfold s
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)
  have hy : ‖y‖^2 ≤ s * B := by
    rw [← real_inner_self_eq_norm_sq]
    unfold y
    rw [sum_inner]
    simp_rw [inner_sum]
    refine (sum_le_sum (fun i _ => sum_le_sum fun j _ => hp i j)).trans ?_
    simp only [← sum_div, sum_add_distrib]
    have hs' := hs
    rw [sum_comm] at hs'
    linarith
  have hid : ⟪y, x⟫ = s := by
    simp only [y, s, a, sum_inner, real_inner_smul_left, sq]
  have hc : s ^ 2 ≤ s * B * ‖x‖ ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hy (sq_nonneg _))
    rw [← mul_pow, ← hid]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity : 0 ≤ ‖y‖ * ‖x‖)]
                           exact abs_real_inner_le_norm y x)
  change s ≤ _
  rcases le_or_gt s 0 with hz | hz
  · exact hz.trans (by positivity)
  · apply le_of_mul_le_mul_left _ hz
    linarith

end Gram
end Mettapedia.QuantumTheory.YangMills.WilsonSignedResponse
