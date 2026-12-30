import Mettapedia.Analysis.PolynomialLocalizationDegree
import Mettapedia.QuantumTheory.YangMills.SU2HaarCap
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedOddRows

/-!
# A degree obstruction in the normalized sixteen-path density

Choose one crossing link, with the other crossings canceling its
contribution at the initial point of a great circle. The output link
is held orthogonal to that plane. The entire variation then comes from
the Haar normalizer. This is a uniform approximation test and uses no
probability estimate on the incoming backgrounds.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open MeasureTheory Finset
open scoped Classical Quaternion InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonRowLocalization

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge MaxwellAveragedBlock
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates SU2WilsonAveragedPaths SU2WilsonAveragedOddRows
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedKernel
open SU2WilsonAveragedClassical (Z_eq_radial)
open SU2WilsonBlockIntegration.Thermal (potential_eq scalar)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open CenteredTileBound (gap)
open SU2HaarCap (cap cap_lower cap_integrable)

private lemma cap_half {v : SU2} (hv : gap v 1 ≤ 1) :
    1 / 2 ≤ pairing v 1 := by
  have hh : gap v 1 ^ 2 ≤ 1 := by
    exact (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans_eq (one_pow _)
  rw [gap, quaternion_one, norm_quaternion_sub_one_sq, potential_eq] at hh
  rw [SU2WilsonAveragedClassical.pairing_one, ← scalar_eq_quaternion_re]
  linarith

/-- A fixed Haar cap gives the exponential rate even arbitrarily far
from the aligned regime. -/
theorem normalizer {s : ℝ} (hs : 0 ≤ s) (q : ℍ) :
    Real.exp (s * ‖q‖ / 2) / 96 ≤ Z s q := by
  rw [Z_eq_radial]
  have hi := (cap_integrable 1 1).const_mul (Real.exp (s * ‖q‖ / 2))
  refine le_trans ?_ (integral_mono hi
    (integrable_continuous_fun _ (weight s (‖q‖ • (1:ℍ))).continuous) ?_)
  · rw [integral_const_mul, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    simpa using cap_lower zero_lt_one le_rfl 1
  · intro v
    simp only [cap]
    split
    · rename_i hv
      simp only [mul_one, weight, ContinuousMap.coe_mk, Real.exp_le_exp]
      have hp := mul_le_mul_of_nonneg_left (cap_half hv) (mul_nonneg hs (norm_nonneg q))
      simp only [pairing, inner_smul_right] at hp ⊢
      linarith
    · rw [mul_zero]
      exact (weight_pos ..).le

/-- A two-plane orthogonal to the identity observation. -/
def plane (z : ℂ) : ℍ := ⟨0, z.re, z.im, 0⟩

@[simp] theorem norm_plane (z : ℂ) : ‖plane z‖ = ‖z‖ := by
  have he : ‖plane z‖ * ‖plane z‖ = ‖z‖^2 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Complex.sq_norm,
      Complex.normSq_apply]
    simp [plane, sq]
  nlinarith [norm_nonneg z, norm_nonneg (plane z)]

def circle (z : ℂ) (hz : ‖z‖ = 1) : SU2 :=
  sphereHomeomorph.symm ⟨plane z, by simp [hz]⟩

@[simp] theorem quaternion_circle (z : ℂ) (hz : ‖z‖ = 1) :
    quaternion (circle z hz) = plane z :=
  congrArg Subtype.val (sphereHomeomorph.apply_symm_apply _)

variable {n : ℕ}

private def index (l : Link 4 n) : CrossingOffset l.2 ≃ Fin 8 :=
  Fintype.equivOfCardEq (by rw [card_crossingOffset, Fintype.card_fin])

/-- The selected fine crossing of an output link. -/
def selected (l : Link 4 n) : Link 4 (doubleIndex n) :=
  crossingLink l ((index l).symm 0)

private lemma injective (l : Link 4 n) : Function.Injective (crossingLink l) := by
  intro i j h
  have he := @crossingLink_injective n ⟨l,i⟩ ⟨l,j⟩ h
  simpa using he

private def assignment (v : SU2) (j : Fin 8) :=
  if j = 0 then v else if j.val < 4 then circle 1 norm_one
    else circle (-1) (by simp)

private def install (l : Link 4 n) (v : SU2) : Field (doubleIndex n) :=
  Function.extend (crossingLink l) (assignment v ∘ index l) (fun _ => 1)

private lemma installed (l : Link 4 n) (v : SU2) (i : CrossingOffset l.2) :
    install l v (crossingLink l i) = assignment v (index l i) :=
  (injective l).extend_apply (assignment v ∘ index l) (fun _ => 1) i

private lemma rooted (l : Link 4 n) (v : SU2) :
    gaugeFix (install l v) = install l v := by
  have hi (e : Link 4 (doubleIndex n)) (he : IsTree e) : install l v e = 1 := by
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨i,rfl⟩
    exact crossingLink_not_tree l i he
  rw [gaugeFix, coordinateGauge_eq_one (install l v) hi]
  funext e
  simp [WilsonDyadicGeometry.gaugeAct]

private lemma within (l l' : Link 4 n) (v : SU2) (i : CrossingOffset l'.2) :
    install l v (withinLink l' i) = 1 := by
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨j,hj⟩
  have hp := congrArg (fun e : Link 4 (doubleIndex n) =>
    (WilsonMaxwellBlock.parity e.1 e.2).val) hj
  simp only [crossingLink, withinLink, WilsonMaxwellBlock.parity, val_cellPoint,
    j.property, withinOffset, Function.update_self, Fin.val_mk, Fin.val_zero, Fin.val_one] at hp
  omega

private lemma update (l : Link 4 n) (v : SU2) :
    Function.update (install l 1) (selected l) v = install l v := by
  funext e
  by_cases h : e = selected l
  · subst e
    simp [selected, installed, assignment]
  rw [Function.update_of_ne h]
  by_cases hi : ∃ i, crossingLink l i = e
  · obtain ⟨i,rfl⟩ := hi
    have hg : index l i ≠ 0 := by
      intro he
      apply h
      rw [selected, ← he, Equiv.symm_apply_apply]
    rw [installed, installed]
    simp [assignment, hg]
  · unfold install
    rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi]

private theorem mean_install (l : Link 4 n) (z : ℂ) (hz : ‖z‖ = 1) :
    mean (install l (circle z hz)) l = (1/8:ℝ) • plane (z-1) := by
  rw [rooted_mean_eq_crossing_sum _ (rooted _ _)]
  simp only [within, installed, quaternion_one, one_mul, mul_one]
  rw [← (index l).symm.sum_comp (fun i : CrossingOffset l.2 =>
    quaternion (assignment (circle z hz) (index l i)) +
    quaternion (assignment (circle z hz) (index l i)))]
  simp only [Equiv.apply_symm_apply]
  have h : plane (-1) = -plane 1 := by apply Quaternion.ext <;> simp [plane]
  have he : plane (z-1) = plane z - plane 1 := by apply Quaternion.ext <;> simp [plane]
  rw [he]
  norm_num [Fin.sum_univ_succ, assignment, quaternion_circle, h]
  module

/-- All links except one crossing stay fixed along the circle. -/
theorem crossing (l : Link 4 n) :
    ∃ U : Field (doubleIndex n), ∀ z : ℂ, ∀ hz : ‖z‖ = 1,
      mean (Function.update U (selected l) (circle z hz)) l = (1/8:ℝ) • plane (z-1) :=
  ⟨install l 1, fun z hz => by rw [update, mean_install]⟩

private theorem perpendicular {s : ℝ} (hs : 0 ≤ s) (z : ℂ) :
    rho s ((1/8:ℝ) • plane (z-1)) 1 ≤ 96 * Real.exp (-(s/16) * ‖z-1‖) := by
  let q := (1/8:ℝ) • plane (z-1)
  have he : pairing 1 q = 0 := by
    simp [pairing_eq_re, q, quaternion_one, Quaternion.re_smul, plane]
  have hw : weight s q 1 = 1 := by simp [weight, he]
  change rho s q 1 ≤ _
  rw [rho, hw, div_le_iff₀ (Z_pos ..)]
  have hn : ‖q‖ = 1/8 * ‖z-1‖ := by
    rw [show q = (1/8:ℝ) • plane (z-1) from rfl, norm_smul, norm_plane,
      Real.norm_of_nonneg (by norm_num)]
  refine le_trans ?_
    (mul_le_mul_of_nonneg_left (normalizer hs q) (by positivity :
      0 ≤ 96 * Real.exp (-(s/16) * ‖z-1‖)))
  rw [hn, show -(s/16) * ‖z-1‖ = -(s * (1/8 * ‖z-1‖) / 2) by ring, Real.exp_neg]
  exact le_of_eq (by field_simp)

/-- A single-link obstruction on the actual dyadic SU(2) kernel. For
each output row we give a common fine background for all precisions.
Any polynomial whose modulus follows the row within a factor two on
the selected crossing circle pays for every doubling up to s/16.
In particular a trigonometric polynomial can be tested after clearing
its negative frequencies by a power of modulus one. -/
theorem degree_bound (l : Link 4 n) :
    ∃ U : Field (doubleIndex n), ∀ s : ℝ, 16 ≤ s →
      ∀ p : Polynomial ℂ, (∀ z : ℂ, ∀ hz : ‖z‖ = 1,
        let a := rho s (mean (Function.update U (selected l) (circle z hz)) l) 1
        a / 2 ≤ ‖p.eval z‖ ∧ ‖p.eval z‖ ≤ 2 * a) →
      ∀ k : ℕ, (2:ℝ)^k ≤ s/16 →
        s/16 * k ≤ 64 * 384 * Real.exp 1 * Real.log (2*384) * (p.natDegree + s/16) := by
  obtain ⟨U,hu⟩ := crossing l
  refine ⟨U,?_⟩
  intro s hs p hp k hk
  let f := Polynomial.C (2:ℂ) * p
  have hd : f.natDegree = p.natDegree :=
    Polynomial.natDegree_C_mul_of_isUnit (by norm_num) p
  have hf (w : ℂ) : ‖f.eval w‖ = 2 * ‖p.eval w‖ := by simp [f]
  have h1 : 1 ≤ ‖f.eval 1‖ := by
    rw [hf]
    have h := (hp 1 norm_one).1
    rw [hu, sub_self, show plane 0 = 0 by apply Quaternion.ext <;> simp [plane], smul_zero,
      rho_zero_center] at h
    linarith
  have h (z : ℂ) (hz : ‖z‖ = 1) :
      ‖f.eval z‖ ≤ 384 * Real.exp (-(s/16) * ‖z-1‖) := by
    rw [hf]
    have ht := (hp z hz).2
    rw [hu] at ht
    linarith [perpendicular (by linarith : 0 ≤ s) z]
  rw [← hd]
  exact Mettapedia.Analysis.PolynomialLocalizationDegree.degree_bound
    (by norm_num) (by linarith) h1 h k hk

end Mettapedia.QuantumTheory.YangMills.WilsonRowLocalization
