import Mettapedia.QuantumTheory.YangMills.WilsonOutputComparison
import Mettapedia.QuantumTheory.YangMills.WilsonCycleResponse

/-!
# From short output rotations to full one-link changes

A rotation of one link lifts to a path of at most the specified number
of equal short rotations. Translating Haar in each summand separately
matches the auxiliary weights in the pointwise posterior estimate.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonOutputComparison

open WilsonBlockElimination WilsonGeneratedFisher
open SU2WilsonAveragedKernel SU2WilsonBlockPilot SU2WilsonCoordinates

lemma short_root {s : ℝ} (hs : 0 ≤ s) {k : ℕ} (hk : 0 < k)
    (hks : s * Real.pi ^ 2 ≤ (k:ℝ)^2) (u : SU2) :
    ∃ q : SU2, q ^ k = u ∧ s * ‖quaternion q - 1‖^2 ≤ 1 := by
  obtain ⟨a, ha, hu⟩ : ∃ a : Vector, ‖a‖ ≤ Real.pi ∧ expChart a = u := by
    by_cases h : -1 < SU2WilsonBlockIntegration.Thermal.scalar u
    · exact ⟨_, (norm_logChart_lt_pi u).le, expChart_logChart u h⟩
    · change u ∈ {v : SU2 | ¬ -1 < SU2WilsonBlockIntegration.Thermal.scalar v} at h
      rw [scalar_compl_chart_singleton, Set.mem_singleton_iff] at h
      refine ⟨_, ?_, h.symm⟩
      apply (sq_le_sq₀ (norm_nonneg _) Real.pi_pos.le).mp
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  let b := (k:ℝ)⁻¹ • a
  refine ⟨expChart b, ?_, ?_⟩
  · have h (n : ℕ) : expChart b ^ n = expChart ((n:ℝ) • b) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ih, Nat.cast_succ, WilsonCycleResponse.expChart_line_add, one_smul]
    rw [h, show (k:ℝ) • b = a from smul_inv_smul₀ (by positivity) a, hu]
  · have h := WilsonCycleResponse.expChart_chord_global b 0
    simp only [sub_zero, expChart_zero, quaternion_one] at h
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) hs).trans ?_
    have hk' : 0 < (k:ℝ) := by positivity
    rw [show ‖b‖ = ‖a‖ / k by simp [b, norm_smul, div_eq_inv_mul], div_pow, ← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by
      rw [one_mul]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha 2) hs).trans hks)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
@[simp] lemma turn_one (i : ι) (v : ι → SU2) : turn i 1 v = v := by
  simp [turn]

omit [Fintype ι] in
@[fun_prop] lemma continuous_turn {Z : Type*} [TopologicalSpace Z] (i : ι)
    {q : Z → SU2} {v : Z → ι → SU2} (hq : Continuous q) (hv : Continuous v) :
    Continuous (fun z ↦ turn i (q z) (v z)) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · subst j
    simp only [turn_self]
    fun_prop
  · simp only [turn_other h]
    fun_prop

open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

/-- The path energy for a simultaneous list of rotations, each applied separately. -/
def changes (G f : C(ι → SU2,ℝ)) (a : ι → SU2) : ℝ :=
  ∫ v, G v * ∑ i, (f (turn i (a i) v) - f v)^2

private lemma translate_step (G f : C(ι → SU2,ℝ)) (q : ι → SU2) (n : ℕ) :
    (∫ v, G v * ∑ i, (f (turn i (q i ^ (n + 1)) v) - f (turn i (q i ^ n) v))^2) =
      ∫ v, ∑ i, G (turn i (q i ^ n)⁻¹ v) * (f (turn i (q i) v) - f v)^2 := by
  simp only [mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_continuous_fun _ (by fun_prop)),
      integral_finsetSum _ (fun i _ ↦ integrable_continuous_fun _ (by fun_prop))]
  refine sum_congr rfl fun i _ ↦ ?_
  have h := integral_mul_left_eq_self (μ := volume)
    (fun v ↦ G (turn i (q i ^ n)⁻¹ v) * (f (turn i (q i) v) - f v)^2)
    (Pi.mulSingle i (q i ^ n))
  change (∫ v, G (turn i (q i ^ n)⁻¹ (turn i (q i ^ n) v)) *
    (f (turn i (q i) (turn i (q i ^ n) v)) - f (turn i (q i ^ n) v))^2) = _ at h
  simpa only [turn_mul, inv_mul_cancel, turn_one, ← pow_succ'] using h

private lemma telescope (G f : C(ι → SU2,ℝ)) (hG : ∀ v, 0 < G v) (q : ι → SU2)
    (k : ℕ) {C : ℝ}
    (h : ∀ n : ℕ, (∫ v, ∑ i, G (turn i (q i ^ n)⁻¹ v) * (f (turn i (q i) v) - f v)^2) ≤ C) :
    changes G f (fun i ↦ q i ^ k) ≤ (k:ℝ)^2 * C := by
  let d (n : ℕ) (v : ι → SU2) (i : ι) :=
    f (turn i (q i ^ (n + 1)) v) - f (turn i (q i ^ n) v)
  have hc (v : ι → SU2) (i : ι) :
      (f (turn i (q i ^ k) v) - f v)^2 ≤ (k:ℝ) * ∑ n ∈ range k, (d n v i)^2 := by
    have hh := sq_sum_le_card_mul_sum_sq (s := range k) (f := fun n ↦ d n v i)
    have hd : (∑ n ∈ range k, d n v i) = f (turn i (q i ^ k) v) - f v := by
      simpa only [pow_zero, turn_one, d] using
        sum_range_sub (fun n ↦ f (turn i (q i ^ n) v)) k
    rwa [card_range, hd] at hh
  calc
    _ ≤ ∫ v, (k:ℝ) * ∑ n ∈ range k, (G v * ∑ i, (d n v i)^2) := by
      refine integral_mono (integrable_continuous_fun _ (by fun_prop))
        (integrable_continuous_fun _ (by unfold d; fun_prop)) fun v ↦ ?_
      simpa only [← mul_sum, sum_comm (s := univ) (t := range k), mul_left_comm (G v) (k:ℝ)]
        using mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun i _ ↦ hc v i)) (hG v).le
    _ ≤ _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun n _ ↦
        integrable_continuous_fun _ (by unfold d; fun_prop))]
      have hs (n : ℕ) : (∫ v, G v * ∑ i, (d n v i)^2) ≤ C :=
        (translate_step G f q n).trans_le (h n)
      have hh := sum_le_sum (s := range k) (fun n _ ↦ hs n)
      simpa only [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, ← sq] using
        mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) k)

/-- The measured squared changes for an arbitrary collection of output rotations
are bounded by the integrated posterior variance. The same length works at every
volume, and no smallness condition on the cross row is needed here. -/
theorem full_changes {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {s : ℝ} (hs : 0 ≤ s)
    (Q : C(X,ι → ℍ)) (hQ : ∀ x i, ‖Q x i‖ ≤ 1) (W : C(X,ℝ)) (hW : ∀ x, 0 < W x)
    {B r : ℝ} (hb : 0 ≤ B) (hr : 0 ≤ r)
    (hB : LinkBound (generatedWeight μ s Q W) B)
    (hc : CrossBound (generatedWeight μ s Q W) r)
    (F : C(X,ℝ)) (a : ι → SU2) {k : ℕ} (hk : 0 < k)
    (hks : s * Real.pi ^ 2 ≤ (k:ℝ)^2) :
    changes (generatedWeight μ s Q W) (prediction μ s Q W hW F) a ≤
      (k:ℝ)^2 * ((Real.exp 1 * B^2 + B*r) *
        ∫ v, generatedWeight μ s Q W v * discarded μ s Q W hW F v) := by
  let G := generatedWeight μ s Q W
  let f := prediction μ s Q W hW F
  let R := discarded μ s Q W hW F
  have hG (v) : 0 < G v :=
    partition_pos μ ((jointDensity s Q W).curry v) (fun x ↦ jointDensity_pos s Q W hW (v,x))
  choose q he hq using fun i ↦ short_root hs hk hks (a i)
  rw [← funext he]
  refine telescope G f hG q k fun n ↦ ?_
  rw [← integral_const_mul]
  refine integral_mono (integrable_continuous_fun _ (by fun_prop))
    (integrable_continuous_fun _ (by fun_prop)) fun v ↦ ?_
  have h := mul_le_mul_of_nonneg_left
    (short_changes μ hs Q hQ W hW hb hr hB hc F v q (fun i ↦ (q i ^ n)⁻¹) hq) (hG v).le
  change G v * ∑ i, G (turn i (q i ^ n)⁻¹ v) / G v * (f (turn i (q i) v) - f v)^2 ≤
    G v * ((Real.exp 1 * B^2 + B*r) * R v) at h
  rw [mul_sum, mul_left_comm (G v) (Real.exp 1 * B^2 + B*r)] at h
  apply le_trans _ h
  refine sum_le_sum fun i _ ↦ le_of_eq ?_
  rw [← mul_assoc, mul_div_cancel₀ _ (hG v).ne']

end Mettapedia.QuantumTheory.YangMills.WilsonOutputComparison
