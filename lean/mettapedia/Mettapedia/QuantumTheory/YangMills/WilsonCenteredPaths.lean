import Mettapedia.Analysis.PositiveDirectionUpdate

/-!
# Directional updates in a centered three-site cell

The outward row at the center combines eight unit quaternions with
multiplicities twelve, nine and six tens. Away from the center each
path can encounter the exceptional vertex in its connector or in its
straight segment. The estimates use the unnormalized sum over the
81 displacements with the connector orders averaged.

The geometry of the visit count is separate from the estimates here.
The latter work in any real inner product space, including at a change
of the gauge frame.
-/

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace
open Finset

namespace Mettapedia.QuantumTheory.YangMills.WilsonCenteredPaths

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Comparison of two polar directions when both radii have a common lower bound. -/
theorem polar {u v : E} {r s b : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hb : 0 ≤ b) (hr : b ≤ r) (hs : b ≤ s) :
    b * ‖u-v‖ ≤ ‖r • u - s • v‖ := by
  have hr' := hb.trans hr
  have hs' := hb.trans hs
  have he : ‖r • u - s • v‖ ^ 2 = (r - s) ^ 2 + r*s*‖u-v‖^2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
      norm_smul, norm_smul, hu, hv, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hr', abs_of_nonneg hs']
    ring
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [he, mul_pow, sq b]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hr hs hb hr') (sq_nonneg _)).trans
    (le_add_of_nonneg_left (sq_nonneg _))

private lemma radial {u x : E} {r ε : ℝ} (hu : ‖u‖ = 1)
    (hr : 0 ≤ r) (hx : ‖r • u - x‖ ≤ ε) : ‖x‖ ≤ ε + r := by
  have he := norm_le_norm_sub_add x (r • u)
  rw [norm_sub_rev, norm_smul, hu, Real.norm_eq_abs, abs_of_nonneg hr, mul_one] at he
  linarith

omit [InnerProductSpace ℝ E] in
private lemma apart (u v x y : E) :
    ‖u-v‖ ≤ ‖u-x‖ + ‖v-y‖ + ‖x-y‖ := by
  have h := norm_le_norm_sub_add (u-v) (x-y)
  rw [show (u-v)-(x-y) = (u-x)-(v-y) by abel] at h
  exact h.trans (add_le_add_left (norm_sub_le _ _) _)

/-- The diameter is halved up to the kernel and background error. The number
thirteen allows ten encounters in the connector and three in the straight part. -/
theorem off_center {u v w : E} {r s d ε : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hd : 0 ≤ d) (hd' : d ≤ 2) (hε : ε ≤ 1)
    (hx : ‖r • u - (81:ℝ) • w‖ ≤ 13 * d + ε)
    (hy : ‖s • v - (81:ℝ) • w‖ ≤ 13 * d + ε) :
    ‖u-v‖ ≤ d/2 + ε/27 := by
  have e : ‖(81:ℝ) • w‖ = 81 := by rw [norm_smul, hw]; norm_num
  have hr' : 54 ≤ r := by linarith [radial hu hr hx]
  have hs' : 54 ≤ s := by linarith [radial hv hs hy]
  have h := apart (r • u) (s • v) ((81:ℝ) • w) ((81:ℝ) • w)
  rw [sub_self, norm_zero] at h
  linarith [polar hu hv (by norm_num : (0:ℝ) ≤ 54) hr' hs']

/-- The extra displacement through the center replaces the opposite departure. -/
def centralRow (a : Fin 8 → E) (i i' : Fin 8) :=
  (10:ℝ) • (∑ j, a j) + ((2:ℝ) • a i - a i')

private lemma central_radius {a : Fin 8 → E} {d : ℝ}
    (ha : ∀ i, ‖a i‖ = 1) (hd : d ≤ 11/10) (hc : ∀ i j, ‖a i - a j‖ ≤ d)
    (i i' : Fin 8) : 31 ≤ ‖centralRow a i i'‖ := by
  have hb (j : Fin 8) : (79:ℝ)/200 ≤ ⟪a i,a j⟫ := by
    have h := (sq_le_sq₀ (norm_nonneg (a i-a j)) (by norm_num : (0:ℝ) ≤ 11/10)).mpr
      ((hc i j).trans hd)
    rw [norm_sub_sq_real, ha, ha] at h
    linarith
  have ht := sum_le_sum (s := univ) (fun j _ => hb j)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at ht
  have hi : ⟪a i,a i'⟫ ≤ 1 := by
    simpa only [ha, one_mul] using real_inner_le_norm (a i) (a i')
  have he : ⟪a i,centralRow a i i'⟫ ≤ ‖centralRow a i i'‖ := by
    simpa only [ha, one_mul] using real_inner_le_norm (a i) (centralRow a i i')
  refine le_trans ?_ he
  rw [centralRow, inner_add_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, ha, inner_sum]
  linarith

/-- At the center a regular outward list remains regular and contracts. -/
theorem center {a : Fin 8 → E} {u v : E} {r s d ε : ℝ} {i i' j j' : Fin 8}
    (ha : ∀ i, ‖a i‖ = 1) (hd : d ≤ 11/10) (hc : ∀ i j, ‖a i - a j‖ ≤ d)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hr : 0 ≤ r) (hs : 0 ≤ s) (hε : ε ≤ 1)
    (hx : ‖r • u - centralRow a i i'‖ ≤ ε)
    (hy : ‖s • v - centralRow a j j'‖ ≤ ε) :
    ‖u-v‖ ≤ d/10 + ε/15 := by
  have hr' : 30 ≤ r := by linarith [central_radius ha hd hc i i', radial hu hr hx]
  have hs' : 30 ≤ s := by linarith [central_radius ha hd hc j j', radial hv hs hy]
  have hvv : ‖centralRow a i i' - centralRow a j j'‖ ≤ 3 * d := by
    rw [centralRow, centralRow, add_sub_add_left_eq_sub,
      show (2:ℝ) • a i - a i' - ((2:ℝ) • a j - a j') =
        (2:ℝ) • (a i - a j) - (a i' - a j') by rw [smul_sub]; abel]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [hc i j, hc i' j']
  linarith [apart (r • u) (s • v) (centralRow a i i') (centralRow a j j'),
    polar hu hv (by norm_num : (0:ℝ) ≤ 30) hr' hs']

end Mettapedia.QuantumTheory.YangMills.WilsonCenteredPaths
