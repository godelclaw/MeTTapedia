import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Stationary orthogonal transports on a finite graph

A divergence-free skew part cancels the constant component of every
competing frame. A Poincaré inequality pays for the remaining variation.
This gives a quantitative global minimum criterion for a stationary
frame, with no closeness assumption on the competitor.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.Analysis.FrameEnergy

open scoped RealInnerProductSpace
open Finset

variable {V E ι : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Squared variation with the prescribed edge multiplicities. -/
def variation (a b : ι → V) (x : V → E) : ℝ := ∑ i, ‖x (a i) - x (b i)‖ ^ 2

/-- Count the deviations from a common vector at the terminal endpoints. -/
def Poincare (E : Type*) [NormedAddCommGroup E] (a b : ι → V) (p : ℝ) : Prop :=
  ∀ x : V → E, ∃ c : E, ∑ i, ‖x (b i) - c‖ ^ 2 ≤ p ^ 2 * variation a b x

/-- Vanishing first variation against all vertex functions, tested on
constant vectors in the fibre. -/
def Stationary (a b : ι → V) (T : ι → E ≃ₗᵢ[ℝ] E) : Prop :=
  ∀ (x : V → E) (c : E),
    ∑ i, ⟪x (a i) - x (b i), (T i).symm c - T i c⟫ = 0

lemma edge_identity (U : E ≃ₗᵢ[ℝ] E) (x y : E) :
    ⟪x, U x⟫ + ⟪y, U y⟫ - 2 * ⟪x, U y⟫ =
      ⟪x - y, U (x - y)⟫ + ⟪x - y, U.symm y - U y⟫ := by
  have he (v : E) : ⟪v, U.symm y⟫ = ⟪y, U v⟫ := by
    rw [← U.inner_map_map, U.apply_symm_apply, real_inner_comm]
  simp only [map_sub, inner_sub_left, inner_sub_right, he]
  ring

lemma edge_lower (U : E ≃ₗᵢ[ℝ] E) {ε : ℝ} (hu : ∀ z, ‖U z - z‖ ≤ ε * ‖z‖)
    (x y c : E) :
    (1 - ε ^ 2 / 2) * ‖x - y‖ ^ 2 - 2 * ε * (‖x - y‖ * ‖y - c‖) ≤
      ⟪x, U x⟫ + ⟪y, U y⟫ - 2 * ⟪x, U y⟫ -
        ⟪x - y, U.symm c - U c⟫ := by
  have hq : (1 - ε ^ 2 / 2) * ‖x - y‖ ^ 2 ≤ ⟪x - y, U (x - y)⟫ := by
    have hs := pow_le_pow_left₀ (norm_nonneg _) (hu (x-y)) 2
    rw [norm_sub_sq_real, U.norm_map, real_inner_comm] at hs
    linarith
  have hk (z : E) : ‖U.symm z - U z‖ ≤ 2 * ε * ‖z‖ := by
    have hv := norm_add_le (U.symm z - z) (z - U z)
    rw [sub_add_sub_cancel] at hv
    have h : ‖U.symm z - z‖ = ‖U z - z‖ := by
      rw [← U.norm_map (U.symm z - z), map_sub, U.apply_symm_apply, norm_sub_rev z]
    rw [h, norm_sub_rev z] at hv
    linarith [hu z]
  have hl := (abs_real_inner_le_norm (x-y) (U.symm (y-c) - U (y-c))).trans
    (mul_le_mul_of_nonneg_left (hk (y-c)) (norm_nonneg _))
  rw [edge_identity]
  have ht := (abs_le.mp hl).1
  simp only [map_sub, inner_sub_right] at ht
  simp only [inner_sub_right]
  linarith

variable {a b : ι → V} {T : ι → E ≃ₗᵢ[ℝ] E} {p ε : ℝ}

theorem vector_bound (h : Stationary a b T) (hp : Poincare E a b p) (hp₀ : 0 ≤ p)
    (hε : 0 ≤ ε) (hu : ∀ i z, ‖T i z - z‖ ≤ ε * ‖z‖) (x : V → E) :
    (1 - ε ^ 2 / 2 - 2 * ε * p) * variation a b x ≤
      ∑ i, (⟪x (a i), T i (x (a i))⟫ + ⟪x (b i), T i (x (b i))⟫ -
        2 * ⟪x (a i), T i (x (b i))⟫) := by
  obtain ⟨c, hc⟩ := hp x
  have hn : 0 ≤ variation a b x := sum_nonneg fun _ _ => sq_nonneg _
  have hcs : ∑ i, ‖x (a i) - x (b i)‖ * ‖x (b i) - c‖ ≤ p * variation a b x := by
    apply le_of_sq_le_sq _ (mul_nonneg hp₀ hn)
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    change variation a b x * _ ≤ _
    exact (mul_le_mul_of_nonneg_left hc hn).trans_eq (by ring)
  have he := sum_le_sum (s := univ) fun i _ =>
    edge_lower (T i) (hu i) (x (a i)) (x (b i)) c
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, h x c, sub_zero] at he
  refine le_trans ?_ he
  rw [sub_mul]
  apply sub_le_sub le_rfl
  rw [mul_assoc (2 * ε) p]
  exact mul_le_mul_of_nonneg_left hcs (by positivity)

variable {κ : Type*} [Fintype κ]

/-- Total squared mismatch on an orthonormal frame. -/
def energy (a b : ι → V) (T : ι → E ≃ₗᵢ[ℝ] E)
    (F : V → OrthonormalBasis κ ℝ E) : ℝ :=
  ∑ i, ∑ k, ‖F (a i) k - T i (F (b i) k)‖ ^ 2

lemma trace_frame (U : E ≃ₗᵢ[ℝ] E) (F G : OrthonormalBasis κ ℝ E) :
    ∑ k, ⟪F k, U (F k)⟫ = ∑ k, ⟪G k, U (G k)⟫ := by
  exact (LinearMap.trace_eq_sum_inner U.toLinearEquiv.toLinearMap F).symm.trans
    (LinearMap.trace_eq_sum_inner _ G)

lemma energy_difference (U : E ≃ₗᵢ[ℝ] E) (F G B : OrthonormalBasis κ ℝ E) :
    ∑ k, (⟪F k, U (F k)⟫ + ⟪G k, U (G k)⟫ - 2 * ⟪F k, U (G k)⟫) =
      (∑ k, ‖F k - U (G k)‖ ^ 2) - ∑ k, ‖B k - U (B k)‖ ^ 2 := by
  simp only [norm_sub_sq_real, U.norm_map, OrthonormalBasis.norm_eq_one,
    sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [trace_frame U F B, trace_frame U G B]
  ring

/-- Global coercivity modulo constant frames. In dimension three these are
the relative rotations between two choices of colour coordinates. -/
theorem frame_bound (h : Stationary a b T) (hp : Poincare E a b p) (hp₀ : 0 ≤ p)
    (hε : 0 ≤ ε) (hu : ∀ i z, ‖T i z - z‖ ≤ ε * ‖z‖)
    (F : V → OrthonormalBasis κ ℝ E) (B : OrthonormalBasis κ ℝ E) :
    (1 - ε ^ 2 / 2 - 2 * ε * p) * ∑ k, variation a b (fun v => F v k) ≤
      energy a b T F - energy a b T (fun _ => B) := by
  rw [mul_sum]
  refine (sum_le_sum (s := univ) (fun k _ =>
    vector_bound h hp hp₀ hε hu (fun v => F v k))).trans_eq ?_
  rw [sum_comm]
  unfold energy
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => energy_difference (T i) (F (a i)) (F (b i)) B

/-- Equality under strict coercivity forces the same frame at the two
ends of every edge, hence a single frame on each connected component. -/
theorem agree (h : Stationary a b T) (hp : Poincare E a b p) (hp₀ : 0 ≤ p)
    (hε : 0 ≤ ε) (hu : ∀ i z, ‖T i z - z‖ ≤ ε * ‖z‖)
    (hsmall : ε ^ 2 / 2 + 2 * ε * p < 1)
    (F : V → OrthonormalBasis κ ℝ E) (B : OrthonormalBasis κ ℝ E)
    (he : energy a b T F ≤ energy a b T (fun _ => B)) (i : ι) (k : κ) :
    F (a i) k = F (b i) k := by
  have hn : ∀ j, 0 ≤ variation a b (fun v => F v j) :=
    fun _ => sum_nonneg fun _ _ => sq_nonneg _
  have hs : (∑ j, variation a b (fun v => F v j)) ≤ 0 :=
    nonpos_of_mul_nonpos_right
      ((frame_bound h hp hp₀ hε hu F B).trans (sub_nonpos.mpr he)) (by linarith)
  have hk := (single_le_sum (f := fun j => variation a b (fun v => F v j))
    (fun j _ => hn j) (mem_univ k)).trans hs
  have hi : ‖F (a i) k - F (b i) k‖ ^ 2 ≤ 0 :=
    (single_le_sum (f := fun l => ‖F (a l) k - F (b l) k‖ ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ i)).trans hk
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

end Mettapedia.Analysis.FrameEnergy
