import Mettapedia.Analysis.ReflectedObservation

/-!
# Detecting slow transfer modes by local observations

For a self-adjoint shift, approximation of the n-th translate by observation
vectors with squared error O(q^(2n)) forces the shift on the invisible
subspace to have norm at most q. Prediction is required on a dense set only.
The constant can vary with the vector. The resulting test uses only even
reflected moments and works without compactness of the transfer.
-/

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace
open ContinuousLinearMap Filter

namespace Mettapedia.Analysis.ReflectedObservation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : E →L[ℝ] E} {x : E} {q : ℝ}

lemma even_form (hT : IsSelfAdjoint T) (n : ℕ) (x : E) :
    ⟪x, (T ^ (2*n)) x⟫ = ‖(T ^ n) x‖ ^ 2 := by
  rw [two_mul, pow_add, mul_apply_eq_comp, ← (hT.pow n).isSymmetric.apply_clm,
    real_inner_self_eq_norm_sq]

/-- Pointwise exponential estimates with variable constants imply the sharp
norm inequality on each test vector. -/
theorem norm_le_of_moments (hT : IsSelfAdjoint T) (hq : 0 < q)
    (hx : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ‖(T ^ n) x‖ ^ 2 ≤ C * q ^ (2*n)) :
    ‖T x‖ ≤ q * ‖x‖ := by
  obtain ⟨C,hC⟩ := hx
  by_contra! h
  have hp : 0 < ‖x‖ := by
    refine norm_pos_iff.mpr fun e => ?_
    simp [e] at h
  let b := ‖T x‖ / ‖x‖
  have hb : q < b := (lt_div_iff₀ hp).mpr h
  have hpos : 0 < b := hq.trans hb
  have hd (j : ℕ) : b ^ (2^j : ℕ) * ‖x‖ ≤ ‖(T ^ (2^j : ℕ)) x‖ := by
    induction j with
    | zero =>
      simp only [pow_zero, pow_one]
      exact le_of_eq (div_mul_cancel₀ _ hp.ne')
    | succ j ih =>
      rw [pow_succ' (2:ℕ)]
      refine (mul_le_mul_iff_right₀ hp).mp ?_
      calc
        _ = (b ^ (2^j : ℕ) * ‖x‖)^2 := by rw [pow_mul' b]; ring
        _ ≤ ‖(T ^ (2^j : ℕ)) x‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) ih _
        _ ≤ _ := by rw [← even_form hT]; exact real_inner_le_norm _ _
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide)
  have hg := tendsto_pow_atTop_atTop_of_one_lt
    (show 1 < b^2 / q^2 from (one_lt_div (by positivity)).mpr (by gcongr))
  obtain ⟨j,hj,hlarge⟩ := ((ht.eventually hC).and
    ((hg.comp ht).eventually (eventually_gt_atTop (C / ‖x‖^2)))).exists
  have he := (pow_le_pow_left₀ (by positivity) (hd j) 2).trans hj
  change C / ‖x‖^2 < (b^2 / q^2) ^ (2^j : ℕ) at hlarge
  rw [div_pow, ← pow_mul, ← pow_mul, div_lt_div_iff₀ (by positivity) (by positivity)] at hlarge
  rw [mul_pow, ← pow_mul, mul_comm (2^j : ℕ) 2] at he
  exact hlarge.not_ge he

variable {V : Submodule ℝ E} [V.HasOrthogonalProjection] {D S : Set E}

omit [CompleteSpace E] [V.HasOrthogonalProjection] in
private lemma powers_mem (hi : ∀ y ∈ V, T y ∈ V) (n : ℕ) {y : E} (hy : y ∈ V) :
    (T ^ n) y ∈ V := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact hi _ ih

omit [V.HasOrthogonalProjection] in
private lemma powers_orthogonal (hT : IsSelfAdjoint T) (hi : ∀ y ∈ V, T y ∈ V)
    (n : ℕ) {y : E} (hy : y ∈ Vᗮ) : (T ^ n) y ∈ Vᗮ := by
  refine (V.mem_orthogonal _).mpr fun w hw => ?_
  rw [← (hT.pow n).isSymmetric.apply_clm]
  exact (V.mem_orthogonal _).mp hy _ (powers_mem hi n hw)

omit [CompleteSpace E] [V.HasOrthogonalProjection] in
private lemma orthogonal_sq {y z : E} (hy : y ∈ V) (hz : z ∈ Vᗮ) :
    ‖y+z‖^2 = ‖y‖^2 + ‖z‖^2 := by
  simp only [sq]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y z
    ((V.mem_orthogonal _).mp hz _ hy)

/-- Allow the predictor to depend on both the fine test and the time shift.
Neither the rate nor the observation space depends on them. -/
theorem invisible_decay (hT : IsSelfAdjoint T) (hi : ∀ y ∈ V, T y ∈ V)
    (hq : 0 < q) (hD : Dense D)
    (hp : ∀ x ∈ D, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ∃ y ∈ V, ‖(T ^ n) x - y‖ ^ 2 ≤ C * q ^ (2*n)) :
    ∀ x ∈ Vᗮ, ‖T x‖ ≤ q * ‖x‖ := by
  have hh : D ⊆ {x | ‖T (x - V.starProjection x)‖ ≤ q * ‖x - V.starProjection x‖} := by
    intro x hx
    obtain ⟨C,hC⟩ := hp x hx
    apply norm_le_of_moments hT hq
    refine ⟨C,hC.mono ?_⟩
    rintro n ⟨y,hy,he⟩
    have hz : (T ^ n) (x - V.starProjection x) ∈ Vᗮ :=
      powers_orthogonal hT hi n (Submodule.sub_starProjection_mem_orthogonal _)
    have hw : (T ^ n) (V.starProjection x) - y ∈ V :=
      V.sub_mem (powers_mem hi n (V.orthogonalProjectionOnto x).property) hy
    refine le_trans ?_ he
    have e := orthogonal_sq hw hz
    rw [show (T ^ n) (V.starProjection x) - y + (T ^ n) (x - V.starProjection x) =
        (T ^ n) x - y by rw [map_sub]; abel] at e
    rw [e]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hc := closure_minimal hh (isClosed_le (by fun_prop) (by fun_prop))
  intro x hx
  have e : ‖T (x - V.starProjection x)‖ ≤ q * ‖x - V.starProjection x‖ :=
    hc (hD x)
  rwa [(V.starProjection_apply_eq_zero_iff.mpr hx), sub_zero] at e

/-- Above the prediction threshold, the operator norm bound is equivalent
to estimates on individual reflected correlations on any dense set of
observed vectors. No common prefactor is required. -/
theorem norm_le_iff_observed (hT : IsSelfAdjoint T) (hi : ∀ y ∈ V, T y ∈ V)
    (hq : 0 < q) (hD : Dense D)
    (hp : ∀ x ∈ D, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ∃ y ∈ V, ‖(T ^ n) x - y‖ ^ 2 ≤ C * q ^ (2*n))
    (hS : (V : Set E) ⊆ closure S) {u : ℝ} (hu : q ≤ u) :
    ‖T‖ ≤ u ↔ ∀ x ∈ S, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ⟪x, (T ^ (2*n)) x⟫ ≤ C * u ^ (2*n) := by
  have hu' := hq.trans_le hu
  constructor
  · intro ht x _
    refine ⟨‖x‖^2, Eventually.of_forall fun n => ?_⟩
    rw [even_form hT]
    have hn : ‖(T ^ n) x‖ ≤ u ^ n * ‖x‖ := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ' T, mul_apply_eq_comp, pow_succ' u, mul_assoc]
        exact (T.le_of_opNorm_le ht _).trans (mul_le_mul_of_nonneg_left ih hu'.le)
    refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
    rw [mul_pow, ← pow_mul, mul_comm n 2, mul_comm]
  intro hs
  have hsub : S ⊆ {x | ‖T x‖ ≤ u * ‖x‖} := by
    intro x hx
    apply norm_le_of_moments hT hu'
    simpa only [even_form hT] using hs x hx
  have hc := closure_minimal hsub (isClosed_le (by fun_prop) (by fun_prop))
  apply T.opNorm_le_bound hu'.le
  intro x
  let y := V.starProjection x
  let z := x - y
  have hy : y ∈ V := (V.orthogonalProjectionOnto x).property
  have hz : z ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hTy : ‖T y‖ ≤ u * ‖y‖ := hc (hS hy)
  have hTz : ‖T z‖ ≤ u * ‖z‖ :=
    (invisible_decay hT hi hq hD hp _ hz).trans (by gcongr)
  have hperp : T z ∈ Vᗮ := by simpa using powers_orthogonal hT hi 1 hz
  have e : y + z = x := by dsimp [z]; abel
  rw [← e, map_add]
  apply le_of_sq_le_sq _ (by positivity)
  rw [orthogonal_sq (hi _ hy) hperp, mul_pow, orthogonal_sq hy hz, mul_add,
    ← mul_pow, ← mul_pow]
  gcongr

/-- A vector with inverse iterates of growth strictly below the reciprocal
error rate lies in the observed subspace. This includes continuous spectral
bands bounded away from the threshold. -/
theorem mem_of_inverse_iterates (hT : IsSelfAdjoint T) (hi : ∀ y ∈ V, T y ∈ V)
    (hq : 0 < q) (hD : Dense D)
    (hp : ∀ x ∈ D, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ∃ y ∈ V, ‖(T ^ n) x - y‖ ^ 2 ≤ C * q ^ (2*n))
    {u : ℝ} (hu : q < u)
    (hx : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ∃ y : E, (T ^ n) y = x ∧ u^n * ‖y‖ ≤ C) :
    x ∈ V := by
  obtain ⟨C,hC⟩ := hx
  rw [← V.orthogonal_orthogonal, Submodule.mem_orthogonal]
  intro z hz
  have hb (n : ℕ) : ‖(T ^ n) z‖ ≤ q^n * ‖z‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' T, mul_apply_eq_comp, pow_succ' q, mul_assoc]
      exact (invisible_decay hT hi hq hD hp _ (powers_orthogonal hT hi _ hz)).trans
        (mul_le_mul_of_nonneg_left ih hq.le)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hq.le (hq.trans hu).le) ((div_lt_one (hq.trans hu)).mpr hu)).mul_const
      (‖z‖ * C)
  have ha : |⟪z, x⟫| ≤ (0:ℝ) * (‖z‖ * C) := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [hC] with n hn
    obtain ⟨y,hy,hy'⟩ := hn
    change |⟪z, x⟫| ≤ (q/u)^n * (‖z‖ * C)
    rw [← hy, ← (hT.pow n).isSymmetric.apply_clm]
    have hu' := hq.trans hu
    calc
      _ ≤ ‖(T ^ n) z‖ * ‖y‖ := abs_real_inner_le_norm _ _
      _ ≤ q^n * ‖z‖ * ‖y‖ := by gcongr; exact hb n
      _ = (q/u)^n * (‖z‖ * (u^n * ‖y‖)) := by rw [div_pow]; field_simp
      _ ≤ _ := by gcongr
  simpa using ha

end Mettapedia.Analysis.ReflectedObservation
