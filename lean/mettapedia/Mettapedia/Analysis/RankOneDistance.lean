import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distance to operators of rank at most one

For compact Hilbert space operators this distance is the second
singular value. We use only the operator norm and a distinguished
top eigenvector. The normalized distance is stable under relative
operator perturbations, including changes of ambient space by
contractive factorizations.
-/

noncomputable section
set_option autoImplicit false

open ContinuousLinearMap
open scoped RealInnerProductSpace

namespace Mettapedia.Analysis.RankOneDistance

section Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Best operator norm error of approximation by a single functional times a vector. -/
def second (T : E →L[ℝ] E) : ℝ :=
  ⨅ p : (E →L[ℝ] ℝ) × E, ‖T - p.1.smulRight p.2‖

theorem le_second {T : E →L[ℝ] E} {a : ℝ}
    (h : ∀ (f : E →L[ℝ] ℝ) (u : E), a ≤ ‖T - f.smulRight u‖) : a ≤ second T :=
  le_ciInf fun p ↦ h p.1 p.2

theorem second_nonneg (T : E →L[ℝ] E) : 0 ≤ second T :=
  le_second fun _ _ ↦ norm_nonneg _

theorem second_le (T : E →L[ℝ] E) (f : E →L[ℝ] ℝ) (u : E) :
    second T ≤ ‖T - f.smulRight u‖ := by
  refine ciInf_le (f := fun p : (E →L[ℝ] ℝ) × E ↦ ‖T - p.1.smulRight p.2‖) ?_ (f, u)
  exact ⟨0, by rintro _ ⟨p,rfl⟩; exact norm_nonneg _⟩

theorem second_le_norm (T : E →L[ℝ] E) : second T ≤ ‖T‖ := by
  simpa using second_le T 0 0

theorem second_sub_le (S T : E →L[ℝ] E) : second S - second T ≤ ‖S - T‖ := by
  rw [sub_le_comm]
  apply le_second
  intro f v
  rw [sub_le_iff_le_add']
  exact (second_le S f v).trans (norm_sub_le_norm_sub_add_norm_sub S T _)

theorem sandwich {U : E →L[ℝ] F} {V : F →L[ℝ] E} (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1)
    (T : E →L[ℝ] E) : ‖U.comp (T.comp V)‖ ≤ ‖T‖ :=
  (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hu).trans
    ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hv)))

theorem second_sandwich {U : E →L[ℝ] F} {V : F →L[ℝ] E}
    (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1) (T : E →L[ℝ] E) :
    second (U.comp (T.comp V)) ≤ second T := by
  apply le_second
  intro f v
  refine (second_le _ (f.comp V) (U v)).trans ?_
  have h : U.comp (T.comp V) - (f.comp V).smulRight (U v) =
      U.comp ((T - f.smulRight v).comp V) := by
    ext x
    simp
  rw [h]
  exact sandwich hu hv _

/-- Ratio to the first singular value, set to zero for the zero operator. -/
def ratio (T : E →L[ℝ] E) := second T / ‖T‖

theorem ratio_nonneg (T : E →L[ℝ] E) : 0 ≤ ratio T :=
  div_nonneg (second_nonneg _) (norm_nonneg _)

theorem ratio_le_one (T : E →L[ℝ] E) : ratio T ≤ 1 :=
  div_le_one_of_le₀ (second_le_norm _) (norm_nonneg _)

theorem ratio_mul_norm (T : E →L[ℝ] E) : ratio T * ‖T‖ = second T := by
  by_cases h : ‖T‖ = 0
  · rw [h, mul_zero]
    exact (second_nonneg _).antisymm ((second_le_norm T).trans h.le)
  exact div_mul_cancel₀ _ h

theorem ratio_sandwich {U : E →L[ℝ] F} {V : F →L[ℝ] E}
    {U' : F →L[ℝ] E} {V' : E →L[ℝ] F} {S : F →L[ℝ] F} {T : E →L[ℝ] E}
    (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1) (hu' : ‖U'‖ ≤ 1) (hv' : ‖V'‖ ≤ 1)
    (hs : U.comp (T.comp V) = S) (ht : U'.comp (S.comp V') = T) :
    ratio S = ratio T := by
  have he : ‖S‖ = ‖T‖ := le_antisymm (hs ▸ sandwich hu hv T) (ht ▸ sandwich hu' hv' S)
  have he' : second S = second T :=
    le_antisymm (hs ▸ second_sandwich hu hv T) (ht ▸ second_sandwich hu' hv' S)
  rw [ratio, ratio, he, he']

/-- The factor two suffices even for a poor approximation. The bound
uses only the reference norm in the denominator. -/
theorem ratio_stability {S T : E →L[ℝ] E} {δ : ℝ} (ht : 0 < ‖T‖)
    (h : ‖S - T‖ ≤ δ * ‖T‖) : |ratio S - ratio T| ≤ 2 * δ := by
  have hb : |(ratio S - ratio T) * ‖T‖| ≤ 2 * ‖S - T‖ := by
    rw [show (ratio S - ratio T) * ‖T‖ =
      second S - second T + ratio S * (‖T‖ - ‖S‖) by
        rw [sub_mul, mul_sub, ratio_mul_norm, ratio_mul_norm]; ring]
    refine (abs_add_le ..).trans ?_
    rw [two_mul, abs_mul, abs_of_nonneg (ratio_nonneg _)]
    refine add_le_add (abs_le.mpr ⟨?_,second_sub_le S T⟩) ?_
    · rw [neg_le, neg_sub, norm_sub_rev S T]
      exact second_sub_le _ _
    · refine (mul_le_of_le_one_left (abs_nonneg _) (ratio_le_one _)).trans ?_
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le _ _
  rw [abs_mul, abs_of_pos ht] at hb
  exact le_of_mul_le_mul_right (hb.trans (by rw [mul_assoc]; gcongr)) ht

end Normed


section Gram

variable {E F W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Factor a map dominated pointwise in norm through the dominating map.
The intermediate range is finite dimensional and may be proper. -/
theorem factor {B : W →L[ℝ] E} {C : W →L[ℝ] F} (h : ∀ x, ‖B x‖ ≤ ‖C x‖) :
    ∃ U : F →L[ℝ] E, ‖U‖ ≤ 1 ∧ U.comp C = B := by
  let R := C.toLinearMap.range
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective _
    C.toLinearMap.range_rangeRestrict
  have he (y : R) : C (g y) = (y : F) :=
    congrArg Subtype.val (DFunLike.congr_fun hg y)
  let A := B.toLinearMap.comp g
  have ha (y : R) : ‖A y‖ ≤ 1 * ‖y‖ := by
    change ‖B (g y)‖ ≤ _
    rw [one_mul]
    exact (h _).trans_eq (congrArg norm (he y))
  let D := A.mkContinuous 1 ha
  refine ⟨D.comp R.orthogonalProjectionOnto, ?_, ?_⟩
  · exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (D.opNorm_le_bound zero_le_one ha)).trans R.orthogonalProjectionOnto_norm_le)
  · ext x
    let y : R := C.toLinearMap.rangeRestrict x
    change D (R.orthogonalProjectionOnto (y : F)) = B x
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    change B (g y) = B x
    have hh := h (g y - x)
    rw [map_sub, map_sub, he] at hh
    change _ ≤ ‖C x - C x‖ at hh
    rw [sub_self, norm_zero] at hh
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

variable [CompleteSpace E] [CompleteSpace F]

/-- Replacing columns by any realization of their Gram form preserves
the normalized second approximation number. The coupling between
columns can be a reflection permutation. -/
theorem ratio_gram {B : W →L[ℝ] E} {C : W →L[ℝ] F}
    (h : ∀ x, ‖B x‖ = ‖C x‖) (J : W →L[ℝ] W) :
    ratio (B.comp (J.comp (adjoint B))) = ratio (C.comp (J.comp (adjoint C))) := by
  obtain ⟨U,hu,hb⟩ := factor (fun x ↦ (h x).le)
  obtain ⟨V,hv,hc⟩ := factor (fun x ↦ (h x).ge)
  refine ratio_sandwich hu ((adjoint.norm_map U).le.trans hu)
    hv ((adjoint.norm_map V).le.trans hv) ?_ ?_
  · rw [← hb, adjoint_comp]
    rfl
  · rw [← hc, adjoint_comp]
    rfl

end Gram

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} {u : E}

/-- Subtract the image of the projection onto the distinguished direction. -/
def residual (T : E →L[ℝ] E) (u : E) := T - (innerSL ℝ u).smulRight (T u)

theorem residual_apply (T : E →L[ℝ] E) (u x : E) :
    residual T u x = T (x - ⟪u,x⟫ • u) := by
  simp [residual]

private theorem on_perp (hs : T.IsSymmetric) (hu : ‖u‖ = 1) (he : T u = ‖T‖ • u)
    (f : E →L[ℝ] ℝ) (v x : E) (hx : ⟪u,x⟫ = 0) :
    ‖T x‖ ≤ ‖T - f.smulRight v‖ * ‖x‖ := by
  let c := ‖T - f.smulRight v‖
  by_cases hb : ‖T‖ ≤ c
  · exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hf : f u ≠ 0 := by
    intro hz
    apply hb
    have H := (T - f.smulRight v).le_opNorm u
    simpa [he,hz,norm_smul,hu] using H
  let a := -(f x / f u)
  have hz : f (x + a • u) = 0 := by
    unfold a
    rw [map_add, map_smul, smul_eq_mul, neg_mul,
      div_mul_cancel₀ _ hf, add_neg_cancel]
  have h1 := (T - f.smulRight v).le_opNorm (x + a • u)
  rw [sub_apply, smulRight_apply, hz, zero_smul, sub_zero, map_add, map_smul, he] at h1
  have H := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have htx : ⟪T x,u⟫ = 0 := by
    change ⟪T.toLinearMap x,u⟫ = 0
    rw [hs x u, show T.toLinearMap u = _ from he, inner_smul_right,
      real_inner_comm u x, hx, mul_zero]
  rw [norm_add_sq_real, inner_smul_right, inner_smul_right, htx, mul_zero, mul_zero,
    mul_zero, add_zero, norm_smul, mul_pow, norm_smul, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, hu, one_pow, mul_one, mul_pow, norm_add_sq_real,
    inner_smul_right, real_inner_comm u x, hx, mul_zero, mul_zero, add_zero,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hu, one_pow, mul_one] at H
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  have hh := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge hb) 2) (sq_nonneg a)
  linarith

/-- For a unit top eigenvector the best error is attained by removing
just that mode. This also covers a multiple top eigenvalue. -/
theorem second_eq (hs : T.IsSymmetric) (hu : ‖u‖ = 1) (he : T u = ‖T‖ • u) :
    second T = ‖residual T u‖ := by
  refine le_antisymm (second_le T _ _) ?_
  apply le_second
  intro f v
  apply opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [residual_apply]
  refine (on_perp hs hu he f v _ ?_).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  · rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]
    ring
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm u x, norm_smul, hu, mul_one,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg ⟪u,x⟫]

theorem residual_symmetric (hs : T.IsSymmetric) (he : T u = ‖T‖ • u) :
    (residual T u).IsSymmetric := by
  intro x y
  have hh : ⟪T x,y⟫ = ⟪x,T y⟫ := hs _ _
  change ⟪residual T u x,y⟫ = ⟪x,residual T u y⟫
  simp only [residual_apply, map_sub, map_smul, he, inner_sub_left,
    inner_sub_right, real_inner_smul_left, inner_smul_right, hh, real_inner_comm u x]
  ring

theorem residual_pow (hs : T.IsSymmetric) (hu : ‖u‖ = 1) (he : T u = ‖T‖ • u)
    {r : ℕ} (hr : 0 < r) : residual (T ^ r) u = residual T u ^ r := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [pow_succ', pow_succ' (residual T u), ← ih]
    ext x
    rw [mul_apply_eq_comp, residual_apply, residual_apply, residual_apply, mul_apply_eq_comp]
    have hperp : ∀ (k : ℕ) (y : E), ⟪u,y⟫ = 0 → ⟪u,(T ^ k) y⟫ = 0 := by
      intro k y hy
      induction k with
      | zero => simpa
      | succ k hk =>
        rw [pow_succ', mul_apply_eq_comp]
        have eq : ⟪u,T ((T ^ k) y)⟫ = ⟪T u,(T ^ k) y⟫ := (hs _ _).symm
        rw [eq,he,real_inner_smul_left,hk,mul_zero]
    rw [hperp n _ (by rw [inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,hu]; ring),
      zero_smul, sub_zero]

variable [CompleteSpace E]

theorem norm_pow_symm [Nontrivial E] (hs : T.IsSymmetric) (r : ℕ) :
    ‖T ^ r‖ = ‖T‖ ^ r := by
  by_cases ht : T = 0
  · subst T
    cases r <;> simp
  have hp := norm_pos_iff.mpr ht
  induction r with
  | zero => simp
  | succ r ih =>
    cases r with
    | zero => simp
    | succ k =>
      apply le_antisymm (norm_pow_le _ _)
      apply le_of_mul_le_mul_right _ (pow_pos hp k)
      have hs' := isSelfAdjoint_iff_isSymmetric.mp
        ((isSelfAdjoint_iff_isSymmetric.mpr hs).pow (k+1))
      have he := norm_adjoint_comp_self (T ^ (k+1))
      rw [hs'.clm_adjoint_eq, ih] at he
      calc
        ‖T‖ ^ (k+1+1) * ‖T‖ ^ k = ‖T‖ ^ (k+1) * ‖T‖ ^ (k+1) := by
          rw [← pow_add, ← pow_add, show k+1+1+k = k+1+(k+1) by omega]
        _ = ‖T ^ (k+1) * T ^ (k+1)‖ := he.symm
        _ = ‖T ^ (k+1+1) * T ^ k‖ := by
          rw [← pow_add, ← pow_add, show k+1+1+k = k+1+(k+1) by omega]
        _ ≤ _ := (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (norm_pow_le _ _) (norm_nonneg _))

/-- The gap ratio of an entire slab is the corresponding power of
the one-step gap ratio, without a positivity assumption on the excited spectrum. -/
theorem ratio_pow (hs : T.IsSymmetric) (hu : ‖u‖ = 1) (he : T u = ‖T‖ • u)
    {r : ℕ} (hr : 0 < r) : ratio (T ^ r) = ratio T ^ r := by
  have : Nontrivial E := ⟨u,0,fun h ↦ by simp [h] at hu⟩
  have hs' := isSelfAdjoint_iff_isSymmetric.mp
    ((isSelfAdjoint_iff_isSymmetric.mpr hs).pow r)
  have he' : (T ^ r) u = ‖T ^ r‖ • u := by
    rw [norm_pow_symm hs]
    clear hr hs'
    induction r with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_apply_eq_comp, he, map_smul, ih, smul_smul, pow_succ']
  rw [ratio, second_eq hs' hu he', residual_pow hs hu he hr,
    norm_pow_symm (residual_symmetric hs he), norm_pow_symm hs, ratio,
    second_eq hs hu he, div_pow]

end Hilbert

end Mettapedia.Analysis.RankOneDistance
