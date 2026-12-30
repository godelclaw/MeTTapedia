import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic

/-!
# Slow spectral subspaces seen by a reflected pair of observations

For a positive transfer operator T and an observation R, the operator
on the observations across a free interval of length d is R T^d R*.
A predictor for a later state in the same slab gives a lower bound
on R. The Rayleigh bounds here compare subspaces in both directions
without choosing a basis in a multiple eigenspace.
-/

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace
open ContinuousLinearMap

namespace Mettapedia.Analysis.ReflectedObservation

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A Rayleigh quotient lower bound on a possibly proper subspace. -/
def Lower (T : E →L[ℝ] E) (V : Submodule ℝ E) (u : ℝ) : Prop :=
  ∀ x ∈ V, u * ‖x‖ ^ 2 ≤ ⟪T x, x⟫

variable {T : E →L[ℝ] E} {V : Submodule ℝ E} {u : ℝ}

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
private lemma cancel_norm (x : E) (y : F) (h : u * ‖x‖ ^ 2 ≤ ‖y‖ * ‖x‖) :
    u * ‖x‖ ≤ ‖y‖ := by
  by_cases hx : x = 0
  · simp [hx]
  rw [sq, ← mul_assoc] at h
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hx)).mp h

theorem Lower.norm (h : Lower T V u) {x : E} (hx : x ∈ V) :
    u * ‖x‖ ≤ ‖T x‖ :=
  cancel_norm x (T x) ((h x hx).trans (real_inner_le_norm _ _))

theorem Lower.power (h : Lower T V u) (hs : T.toLinearMap.IsSymmetric)
    (hi : ∀ x ∈ V, T x ∈ V) (hu : 0 ≤ u) (n : ℕ) :
    Lower (T ^ n) V (u ^ n) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro x _
    simp
  | one => simpa
  | more n hn _ =>
    intro x hx
    rw [pow_succ' T, pow_succ T, mul_apply_eq_comp, mul_apply_eq_comp,
      hs.apply_clm, pow_add]
    calc
      _ = u ^ n * (u * ‖x‖) ^ 2 := by ring
      _ ≤ u ^ n * ‖T x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (h.norm hx) 2)
          (by positivity)
      _ ≤ _ := hn (T x) (hi x hx)

lemma positive_power (ht : T.IsPositive) (d : ℕ) (x : E) :
    0 ≤ ⟪(T ^ d) x, x⟫ := by
  have h : Lower T ⊤ 0 := by
    intro y _
    simpa using ht.inner_nonneg_left y
  exact (by positivity : 0 ≤ (0 : ℝ) ^ d * ‖x‖ ^ 2).trans
    (h.power ht.isSymmetric (by simp) le_rfl d x (by simp))

variable [CompleteSpace E] [CompleteSpace F]

/-- Compression of d transfer steps between reflected observations. -/
def observed (R : E →L[ℝ] F) (T : E →L[ℝ] E) (d : ℕ) : F →L[ℝ] F :=
  R.comp ((T ^ d).comp (adjoint R))

lemma observed_form (R : E →L[ℝ] F) (d : ℕ) (y : F) :
    ⟪observed R T d y, y⟫ = ⟪(T ^ d) (adjoint R y), adjoint R y⟫ := by
  simp [observed, adjoint_inner_right]

lemma projection_lower (ht : T.IsPositive) (hi : ∀ x ∈ V, T x ∈ V)
    (h : Lower T V u) (hu : 0 ≤ u) [V.HasOrthogonalProjection] (d : ℕ) (x : E) :
    u ^ d * ‖V.starProjection x‖ ^ 2 ≤ ⟪(T ^ d) x, x⟫ := by
  let y := V.starProjection x
  let z := x - y
  have hy : y ∈ V := (V.orthogonalProjectionOnto x).property
  have hz : z ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hym : (T ^ d) y ∈ V := by
    induction d with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ' T, mul_apply_eq_comp]
      exact hi _ ih
  have he : ⟪(T ^ d) y, z⟫ = 0 := (V.mem_orthogonal z).mp hz _ hym
  have he' : ⟪(T ^ d) z, y⟫ = 0 := by
    rw [(ht.isSelfAdjoint.pow d).isSymmetric.apply_clm, real_inner_comm, he]
  calc
    _ ≤ ⟪(T ^ d) y, y⟫ := h.power ht.isSymmetric hi hu _ _ hy
    _ ≤ ⟪(T ^ d) (y+z), y+z⟫ := by
      simp only [map_add, inner_add_left, inner_add_right, he, he', add_zero, zero_add]
      exact le_add_of_nonneg_right (positive_power ht _ _)
    _ = _ := by rw [show y + z = x by dsimp [z]; abel]


variable {R : E →L[ℝ] F} {s : ℝ}

omit [CompleteSpace E] [CompleteSpace F] in
lemma visible (h : Lower T V u) (hs : T.toLinearMap.IsSymmetric)
    (hi : ∀ x ∈ V, T x ∈ V) (hu : 0 ≤ u) (k : ℕ) {x : E} (hx : x ∈ V)
    (w : F) (hw : ‖w‖ ≤ ‖x‖)
    (herr : ⟪(T ^ k) x, x⟫ - ⟪R x, w⟫ ≤ (u ^ k / 2) * ‖x‖ ^ 2) :
    u ^ k / 2 * ‖x‖ ≤ ‖R x‖ := by
  apply cancel_norm
  refine le_trans ?_ ((real_inner_le_norm (R x) w).trans
    (mul_le_mul_of_nonneg_left hw (norm_nonneg _)))
  linarith [h.power hs hi hu k x hx]

omit [CompleteSpace E] [CompleteSpace F] in
lemma injective_on (hs : 0 < s) (hR : ∀ x ∈ V, s * ‖x‖ ≤ ‖R x‖) :
    Function.Injective (R.toLinearMap.comp V.subtype) := by
  intro x y heq
  change R x = R y at heq
  have hh := hR _ (V.sub_mem x.property y.property)
  rw [map_sub, heq, sub_self, norm_zero] at hh
  have hz : ‖(x : E) - (y : E)‖ ≤ 0 := by
    exact (mul_le_mul_iff_right₀ hs).mp (by rwa [mul_zero])
  exact Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp hz))

lemma projection_norm [V.HasOrthogonalProjection]
    (hR : ∀ x ∈ V, s * ‖x‖ ≤ ‖R x‖) {x : E} (hx : x ∈ V) :
    s * ‖R x‖ ≤ ‖V.starProjection (adjoint R (R x))‖ := by
  let z := adjoint R (R x)
  have he := (V.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal z) x hx
  rw [inner_sub_right, sub_eq_zero, show z = adjoint R (R x) from rfl, adjoint_inner_right,
    real_inner_self_eq_norm_sq] at he
  by_cases hx0 : x = 0
  · simp [hx0]
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hx0)).mp
  calc
    ‖x‖ * (s * ‖R x‖) = (s * ‖x‖) * ‖R x‖ := by ring
    _ ≤ ‖R x‖ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (hR x hx) (norm_nonneg _)
    _ ≤ _ := he.le.trans (real_inner_le_norm _ _)

/-- A subspace with a predictor of the specified accuracy maps
injectively to a trial subspace for the observed correlations. -/
theorem forward (ht : T.IsPositive) (hi : ∀ x ∈ V, T x ∈ V)
    (h : Lower T V u) (hu : 0 < u) [V.HasOrthogonalProjection] (k d : ℕ)
    (hp : ∀ x ∈ V, ∃ w : F, ‖w‖ ≤ ‖x‖ ∧
        ⟪(T ^ k) x, x⟫ - ⟪R x, w⟫ ≤ (u ^ k / 2) * ‖x‖ ^ 2) :
    Function.Injective (R.toLinearMap.comp V.subtype) ∧
      Lower (observed R T d) (V.map R.toLinearMap) (u ^ (d + 2*k) / 4) := by
  have hR : ∀ x ∈ V, u ^ k / 2 * ‖x‖ ≤ ‖R x‖ := by
    intro x hx
    obtain ⟨w, hw, herr⟩ := hp x hx
    exact visible h ht.isSymmetric hi hu.le k hx w hw herr
  refine ⟨injective_on (by positivity) hR, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  change u ^ (d + 2*k) / 4 * ‖R x‖ ^ 2 ≤ ⟪observed R T d (R x), R x⟫
  rw [observed_form]
  calc
    _ = u ^ d * (u ^ k / 2 * ‖R x‖) ^ 2 := by rw [pow_add, mul_comm 2 k, pow_mul]; ring
    _ ≤ _ := le_trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (projection_norm hR hx) 2) (pow_nonneg hu.le d))
      (projection_lower ht hi h hu.le d _)

/-- A positive trial subspace on the observation side lifts through
the adjoint without loss when the observation is a contraction. -/
theorem backward {W : Submodule ℝ F} (d : ℕ) (hR : ‖R‖ ≤ 1) (hs : 0 < s)
    (h : Lower (observed R T d) W s) :
    Function.Injective ((adjoint R).toLinearMap.comp W.subtype) ∧
      Lower (T ^ d) (W.map (adjoint R).toLinearMap) s := by
  have hform (y : F) (hy : y ∈ W) :
      s * ‖y‖ ^ 2 ≤ ⟪(T ^ d) (adjoint R y), adjoint R y⟫ :=
    (h y hy).trans_eq (observed_form R d y)
  constructor
  · intro x y heq
    change adjoint R x = adjoint R y at heq
    have hh := hform _ (W.sub_mem x.property y.property)
    rw [map_sub, heq, sub_self, inner_zero_right] at hh
    by_contra hne
    have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr (fun hc => hne (Subtype.ext hc)))
    exact (not_lt.mpr hh) (mul_pos hs (pow_pos hpos 2))
  · rintro x ⟨y, hy, rfl⟩
    have hle : ‖adjoint R y‖ ≤ ‖y‖ := calc
      _ ≤ ‖adjoint R‖ * ‖y‖ := (adjoint R).le_opNorm y
      _ ≤ ‖y‖ := by rw [LinearIsometryEquiv.norm_map]; exact mul_le_of_le_one_left (norm_nonneg _) hR
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) hs.le).trans
      (hform y hy)

end Mettapedia.Analysis.ReflectedObservation
