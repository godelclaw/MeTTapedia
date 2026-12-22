import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Separating growth rates of a signed heat trace

Consider atoms with attenuation E and signed momentum p. Their signs
are allowed to vary with p. A bound as time grows at speed v excludes
every active exponent v p − E > 0 if no two distinct momenta have
the same exponent. A countable exceptional set of speeds is harmless.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace Mettapedia.Analysis.ThermalSpectrum

variable {ι : Type*} {w q : ι → ℝ}

/-- The sign may differ between distinct heat multipliers. Only atoms
with precisely the same multiplier have to be compatible. -/
theorem multiplier_le_one (hp : ∀ i, 0 ≤ q i) (hs : Summable q)
    (hw : ∀ i, |w i| ≤ 1) (hc : ∀ i j, q i = q j → 0 ≤ w i * w j)
    (hb : ∃ C : ℝ, ∀ n : ℕ, |∑' i, w i * q i * q i ^ n| ≤ C) :
    ∀ i, w i ≠ 0 → q i ≤ 1 := by
  classical
  intro i hi
  by_contra! h
  let S := {j | w j ≠ 0 ∧ 1 < q j}
  have hiS : i ∈ S := ⟨hi,h⟩
  have hf : S.Finite := by
    have hh := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
    exact (eventually_cofinite.mp hh).subset fun j hj => not_lt.mpr hj.2.le
  obtain ⟨k, hk, hmax⟩ := S.exists_max_image q hf ⟨i,hiS⟩
  have hkq : 1 < q k := hk.2
  have hk0 := lt_trans zero_lt_one hkq
  have htop (j) (hj : w j ≠ 0) : q j ≤ q k := by
    rcases le_or_gt (q j) 1 with h'|h'
    · exact h'.trans hkq.le
    exact hmax j ⟨hj,h'⟩
  let d (j) := if q j = q k then w j * q j else 0
  let a (n : ℕ) (j) := w j * q j * (q j / q k)^n
  have hbound (n : ℕ) (j) : ‖a n j‖ ≤ q j := by
    by_cases hj : w j = 0
    · simpa [a, hj] using hp j
    have ht : (q j / q k)^n ≤ 1 := pow_le_one₀ (div_nonneg (hp j) hk0.le) ((div_le_one hk0).mpr (htop j hj))
    simp only [a, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp j),
      abs_of_nonneg (pow_nonneg (div_nonneg (hp j) hk0.le) n)]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (hp j)) ht).trans
      (mul_le_of_le_one_left (hp j) (hw j))
  have hl : Tendsto (fun n => ∑' j, a n j) atTop (𝓝 (∑' j, d j)) := by
    refine tendsto_tsum_of_dominated_convergence hs ?_ (Eventually.of_forall hbound)
    intro j
    by_cases hj : w j = 0
    · simp [a, d, hj]
    by_cases he : q j = q k
    · simp [a, d, he, div_self hk0.ne']
    have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (hp j) hk0.le)
      ((div_lt_one hk0).mpr (lt_of_le_of_ne (htop j hj) he))
    simpa [d, a, he] using hh.const_mul (w j * q j)
  obtain ⟨C,hC⟩ := hb
  have hz : Tendsto (fun n => ∑' j, a n j) atTop (𝓝 0) := by
    have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hk0.le)
      (inv_lt_one_of_one_lt₀ hkq)
    refine squeeze_zero_norm (a := fun n => C * (q k)⁻¹ ^ n) (fun n => ?_)
      (by simpa using hh.const_mul C)
    have he (j) : a n j = w j * q j * q j ^ n * (q k)⁻¹ ^ n := by
      simp only [a, div_eq_mul_inv, mul_pow, mul_assoc]
    simp_rw [he]
    rw [tsum_mul_right, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hk0.le) n)]
    exact mul_le_mul_of_nonneg_right (hC n) (pow_nonneg (inv_nonneg.mpr hk0.le) n)
  have hd : Summable d := by
    refine hs.of_norm_bounded fun j => ?_
    by_cases he : q j = q k
    · simpa only [d, ite_eq_left he, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp j)] using
        mul_le_of_le_one_left (hp j) (hw j)
    · simpa [d, he] using hp j
  have hn (j) : 0 ≤ w k * d j := by
    unfold d
    split
    · next he => rw [← mul_assoc]; exact mul_nonneg (hc k j he.symm) (hp j)
    · simp
  have hpos : 0 < w k * d k := by
    simp only [d, ite_true, ← mul_assoc, ← sq]
    exact mul_pos (sq_pos_of_ne_zero hk.1) hk0
  have hpos' := (hd.mul_left (w k)).tsum_pos hn k hpos
  rw [tsum_mul_left, tendsto_nhds_unique hl hz, mul_zero] at hpos'
  exact lt_irrefl _ hpos'

def heat (E p : ι → ℝ) (v : ℝ) (i : ι) := Real.exp (v * p i - E i)

/-- A bound for the signed trace at each speed separately gives an exact
support condition. No uniformity of the constants as v approaches ±1
and no spectral separation hypothesis on the tilts are needed. -/
theorem cone [Countable ι] {E p : ι → ℝ}
    (hw : ∀ i, |w i| ≤ 1) (hc : ∀ i j, p i = p j → 0 ≤ w i * w j)
    (hs : ∀ v ∈ Ioo (-1 : ℝ) 1, Summable (heat E p v))
    (hb : ∀ v ∈ Ioo (-1 : ℝ) 1, ∃ C : ℝ, ∀ n : ℕ,
      |∑' i, w i * heat E p v i * heat E p v i ^ n| ≤ C) :
    ∀ i, w i ≠ 0 → |p i| ≤ E i := by
  intro i hi
  let slopes (a : ι × ι) := (E a.1 - E a.2) / (p a.1 - p a.2)
  have hd := (Set.countable_range slopes).dense_compl ℝ
  have hgood : Ioo (-1 : ℝ) 1 ⊆ {v : ℝ | v * p i ≤ E i} := by
    intro v hv
    by_contra h
    change ¬ v * p i ≤ E i at h
    have hu : IsOpen (Ioo (-1 : ℝ) 1 ∩ {v | E i < v * p i}) :=
      isOpen_Ioo.inter (isOpen_lt continuous_const (continuous_id.mul continuous_const))
    obtain ⟨u, hu', hlu, hlt⟩ := hd.exists_mem_open hu ⟨v,hv,lt_of_not_ge h⟩
    have he (j k) (hjk : heat E p u j = heat E p u k) : p j = p k := by
      by_contra hne
      refine hu' ⟨(j,k), ?_⟩
      change (E j - E k) / (p j - p k) = u
      rw [div_eq_iff (sub_ne_zero.mpr hne)]
      linarith [Real.exp_injective hjk]
    have hq := multiplier_le_one (fun j => (Real.exp_pos _).le) (hs u hlu) hw
      (fun j k h => hc j k (he j k h)) (hb u hlu) i hi
    exact (Real.exp_le_one_iff.mp hq).not_gt (sub_pos.mpr hlt)
  have hcl := closure_minimal hgood
    (isClosed_le (continuous_id.mul continuous_const) continuous_const)
  rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at hcl
  have ha : (-1 : ℝ) * p i ≤ E i := hcl ⟨le_rfl,by norm_num⟩
  have hb' : (1 : ℝ) * p i ≤ E i := hcl ⟨by norm_num,le_rfl⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Mettapedia.Analysis.ThermalSpectrum
