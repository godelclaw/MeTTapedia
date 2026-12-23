import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Lattice sums with an integrable central singularity

The momentum lattice has cell volume `n⁻ᵈ`. A symbol can be discontinuous
on a null set and grow as fast as `|x|^(1-d)` at the omitted origin.
Rounding down never enlarges the radial majorant by more than a fixed
factor on cells whose sample is nonzero.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology
namespace Mettapedia.Analysis.LatticeQuadrature

abbrev Space (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι

variable {ι : Type*} [Fintype ι]

def point (k : ι → ℤ) : Space ι := WithLp.toLp 2 fun i => (k i : ℝ)

def index (n : ℕ) (x : Space ι) (i : ι) := ⌊(n : ℝ) * x i⌋

def tag (n : ℕ) (x : Space ι) : Space ι := (n : ℝ)⁻¹ • point (index n x)

def meshSum (n : ℕ) (F : Space ι → ℝ) :=
  ∑' k : ι → ℤ, F ((n : ℝ)⁻¹ • point k) / (n : ℝ) ^ Fintype.card ι

lemma measurable_index (n : ℕ) : Measurable (index (ι := ι) n) := by
  apply measurable_pi_lambda
  intro i
  exact ((measurable_const (a := (n : ℝ))).mul ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).measurable)).floor

lemma measurable_sample (F : Space ι → ℝ) (n : ℕ) :
    Measurable fun x => F (tag n x) :=
  (measurable_of_countable fun k : ι → ℤ => F ((n : ℝ)⁻¹ • point k)).comp (measurable_index n)

lemma cell_volume {n : ℕ} (hn : 0 < n) (k : ι → ℤ) :
    volume.real {x : Space ι | index n x = k} = ((n : ℝ) ^ Fintype.card ι)⁻¹ := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  let sides := fun i => Ico ((k i : ℝ) / n) ((k i + 1 : ℝ) / n)
  have he : {x : Space ι | index n x = k} = WithLp.ofLp ⁻¹' (univ.pi sides) := by
    ext x
    simp [funext_iff, index, Int.floor_eq_iff, sides, div_le_iff₀ hp, lt_div_iff₀ hp,
      mul_comm (n : ℝ)]
  have hs : MeasurableSet (univ.pi sides) := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [measureReal_def, he, (PiLp.volume_preserving_ofLp ι).measure_preimage hs.nullMeasurableSet,
    volume_pi_pi]
  have hid (i : ι) : (k i + 1 : ℝ) / n - (k i : ℝ) / n = (n : ℝ)⁻¹ := by ring
  simp [sides, Real.volume_Ico, hid, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le)]

lemma mesh_hasSum {n : ℕ} (hn : 0 < n) (F : Space ι → ℝ)
    (hi : Integrable fun x => F (tag n x)) :
    HasSum (fun k : ι → ℤ => F ((n : ℝ)⁻¹ • point k) / (n : ℝ) ^ Fintype.card ι)
      (∫ x, F (tag n x)) := by
  let s := fun k : ι → ℤ => {x : Space ι | index n x = k}
  have hm (k) : MeasurableSet (s k) := (measurable_index n) (measurableSet_singleton k)
  have hd : Pairwise (Function.onFun Disjoint s) :=
    fun i j h => disjoint_left.mpr fun _ hi hj => h (Eq.trans (Eq.symm hi) hj)
  have hu : ⋃ k, s k = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨index n x, rfl⟩
  have h := hasSum_integral_iUnion hm hd (hi.integrableOn (s := ⋃ k, s k))
  rw [hu, setIntegral_univ] at h
  refine h.congr_fun fun k => ?_
  have he : EqOn (fun x => F (tag n x)) (fun _ => F ((n : ℝ)⁻¹ • point k)) (s k) := by
    intro x hx
    dsimp [tag]
    rw [show index n x = k from hx]
  rw [setIntegral_congr_fun (hm k) he, setIntegral_const, cell_volume hn, smul_eq_mul,
    div_eq_mul_inv, mul_comm]
lemma unit_error (x : Space ι) (n : ℕ) :
    ‖(n : ℝ) • x - point (index n x)‖ ≤ Real.sqrt (Fintype.card ι) := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _i : ι, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      change ‖(n : ℝ) * x i - (⌊(n : ℝ) * x i⌋ : ℝ)‖ ^ 2 ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      exact pow_le_one₀ (sub_nonneg.mpr (Int.floor_le _)) (sub_le_iff_le_add'.mpr
        (Int.lt_floor_add_one _).le)
    _ = _ := by simp

lemma error_le {n : ℕ} (hn : 0 < n) (x : Space ι) :
    ‖x - tag n x‖ ≤ Real.sqrt (Fintype.card ι) / (n : ℝ) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hp, mul_comm, ← Real.norm_of_nonneg hp.le, ← norm_smul, smul_sub,
    tag, smul_inv_smul₀ hp.ne']
  exact unit_error x n

lemma tendsto_tag (x : Space ι) : Tendsto (fun n => tag n x) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := Real.sqrt (Fintype.card ι))).div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [norm_sub_rev]
  exact error_le hn x

lemma point_lower {k : ι → ℤ} (hk : point k ≠ 0) : 1 ≤ ‖point k‖ := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! h
    apply hk
    ext i
    change (k i : ℝ) = 0
    simp [h]
  refine le_trans ?_ (PiLp.norm_apply_le (point k) i)
  change 1 ≤ ‖(k i : ℝ)‖
  rw [Real.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hi

lemma norm_le_tag {n : ℕ} {x : Space ι} (h : tag n x ≠ 0) :
    ‖x‖ ≤ (1 + Real.sqrt (Fintype.card ι)) * ‖tag n x‖ := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp [tag] at h)
  have he : (n : ℝ)⁻¹ ≤ ‖tag n x‖ := by
    rw [tag, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact le_mul_of_one_le_right (by positivity)
      (point_lower (by intro hp; simp [tag, hp] at h))
  rw [add_mul, one_mul, add_comm]
  apply (norm_le_norm_sub_add x (tag n x)).trans
  gcongr
  exact (error_le hn x).trans (by rw [div_eq_mul_inv]; gcongr)

/-- Compactly supported symbols of order at worst `1-d` at zero.
We sample the central cell with value zero. -/
def Admissible (F : Space ι → ℝ) : Prop :=
  F 0 = 0 ∧ ∃ C R : ℝ, 0 ≤ C ∧ ∀ x, F x ≠ 0 →
    ‖x‖ < R ∧ ‖F x‖ * ‖x‖ ^ (Fintype.card ι - 1) ≤ C

variable [Nonempty ι] {F : Space ι → ℝ}

theorem Admissible.dominated (h : Admissible F) :
    ∃ B : Space ι → ℝ, Integrable B ∧ ∀ n x, ‖F (tag n x)‖ ≤ B x := by
  obtain ⟨h0, C, R, hC, hF⟩ := h
  let d := Fintype.card ι - 1
  let K := 1 + Real.sqrt (Fintype.card ι)
  have hk : 0 < K := by unfold K; positivity
  let G := fun r : ℝ => C * K ^ d / r ^ d
  refine ⟨(ball 0 (K * R)).indicator (fun x : Space ι => G ‖x‖), ?_, ?_⟩
  · apply IntegrableOn.integrable_indicator _ measurableSet_ball
    rw [integrableOn_fun_norm_addHaar volume (f := G)]
    refine (integrableOn_const (C := C * K ^ d) (measure_Ioo_lt_top.ne)).congr_fun ?_
      measurableSet_Ioo
    intro x hx
    have hx0 : 0 < x := hx.1
    simp only [Space, finrank_euclideanSpace, smul_eq_mul, G, d]
    field_simp
  intro n x
  by_cases hx : F (tag n x) = 0
  · rw [hx, norm_zero]
    exact indicator_nonneg (fun _ _ => by unfold G; positivity) x
  have ht := norm_le_tag (x := x) (n := n) (by intro ht; exact hx (ht ▸ h0))
  have hl := hF _ hx
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr (by
    rintro rfl
    apply hx
    rw [show tag n (0 : Space ι) = 0 by ext i; simp [tag, point, index], h0])
  rw [indicator_of_mem (mem_ball_zero_iff.mpr (ht.trans_lt
    (mul_lt_mul_of_pos_left hl.1 hk)))]
  apply (le_div_iff₀ (pow_pos hx0 d)).mpr
  calc
    _ ≤ ‖F (tag n x)‖ * (K * ‖tag n x‖) ^ d := by gcongr
    _ = ‖F (tag n x)‖ * ‖tag n x‖ ^ d * K ^ d := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hl.2 (by positivity)

theorem Admissible.integrable_sample (h : Admissible F) (n : ℕ) :
    Integrable fun x => F (tag n x) := by
  obtain ⟨_, hi, hb⟩ := h.dominated
  exact hi.mono' (measurable_sample F n).aestronglyMeasurable (.of_forall (hb n))

theorem Admissible.summable (h : Admissible F) {n : ℕ} (hn : 0 < n) :
    Summable (fun k : ι → ℤ => F ((n : ℝ)⁻¹ • point k) / (n : ℝ) ^ Fintype.card ι) :=
  (mesh_hasSum hn F (h.integrable_sample n)).summable

theorem Admissible.tendsto (h : Admissible F) (hc : ∀ᵐ x, ContinuousAt F x) :
    Tendsto (fun n => meshSum n F) atTop (𝓝 (∫ x, F x)) := by
  obtain ⟨B, hi, hb⟩ := h.dominated
  have ht : Tendsto (fun n => ∫ x, F (tag n x)) atTop (𝓝 (∫ x, F x)) := by
    refine tendsto_integral_of_dominated_convergence B
      (fun n => (measurable_sample F n).aestronglyMeasurable) hi
      (fun n => .of_forall (hb n)) ?_
    exact hc.mono fun x hx => hx.tendsto.comp (tendsto_tag x)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (mesh_hasSum hn F (h.integrable_sample n)).tsum_eq.symm

end Mettapedia.Analysis.LatticeQuadrature
