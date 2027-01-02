import Mettapedia.QuantumTheory.YangMills.CompactTransferGap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.UniformSpace.Dini

/-!
# Even transfer traces and multiplicity

The eigenbasis includes multiplicities and the kernel. Compactness of the
space of sections allows integration of Parseval's identity by Dini's theorem
without imposing a countable index on a Hilbert basis.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.CompactTransferGap

universe u

namespace CompactSpectral

open Module.End

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Combine Hilbert bases on the eigenspaces of a compact symmetric operator. -/
theorem exists_eigenbasis (T : H →L[ℝ] H) (hc : IsCompactOperator T) (hs : T.IsSymmetric) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℝ H) (e : ι → ℝ), ∀ i, T (b i) = e i • b i := by
  let V (t : ℝ) := eigenspace T.toLinearMap t
  have (t : ℝ) : CompleteSpace (V t) := by
    have h : IsClosed (V t : Set H) := by
      change IsClosed {x | x ∈ eigenspace T.toLinearMap t}
      simp only [mem_eigenspace_iff]
      exact isClosed_eq T.continuous (continuous_const.smul continuous_id)
    exact h.completeSpace_coe
  choose ι b _ using fun t => exists_hilbertBasis ℝ (V t)
  let v : (Σ t, ι t) → H := fun i => (b i.1 i.2 : H)
  have ho : Orthonormal ℝ v :=
    hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      (v_family := fun t => ⇑(b t)) (fun t => (b t).orthonormal)
  have hd : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    apply bot_unique
    rw [← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs,
        ← Submodule.orthogonal_closure (Submodule.span ℝ (Set.range v))]
    refine Submodule.orthogonal_le (iSup_le fun t => ?_)
    intro w hw
    let y : V t := ⟨w, hw⟩
    have ht := ((b t).hasSum_repr y).mapL (V t).subtypeL
    apply mem_closure_of_tendsto ht
    filter_upwards with s
    apply Submodule.sum_mem
    intro i _
    change (b t).repr y i • v ⟨t,i⟩ ∈ Submodule.span ℝ (Set.range v)
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  refine ⟨_, HilbertBasis.mkOfOrthogonalEqBot ho hd, fun i => i.1, ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact fun i => mem_eigenspace_iff.mp (b i.1 i.2).property

/-- A lower bound on the number of large terms from three moments.
The scale uses only the first two moments, with the third used for counting. -/
theorem many_large {ι : Type*} (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    {A B C : ℝ} (hA : HasSum a A) (hB : HasSum (fun i => a i ^ 2) B)
    (hC : HasSum (fun i => (a i ^ 2)^2) C) (hp : 0 < A) (hq : 0 < B) :
    ∃ s : Finset ι, (∀ i ∈ s, B/(2*A) ≤ a i) ∧ B^2 ≤ 4*s.card*C := by
  classical
  let t := B/(2*A)
  have ht : 0 < t := by unfold t; positivity
  have hf : {i | t ≤ a i}.Finite := by
    have h := hA.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds ht)
    simpa [Filter.eventually_cofinite] using h
  let s := hf.toFinset
  have hm (i : ι) : i ∈ s ↔ t ≤ a i := hf.mem_toFinset
  refine ⟨s, fun i hi => (hm i).mp hi, ?_⟩
  have hcut : B ≤ t*A + ∑ i ∈ s, a i^2 := by
    have hs : HasSum (fun i => if i ∈ s then a i^2 else 0) (∑ i ∈ s, a i^2) := by
      convert! hasSum_sum_of_ne_finset_zero (s := s)
        (f := fun i => if i ∈ s then a i^2 else 0) (fun i hi => ite_eq_right hi) using 1
      exact Finset.sum_congr rfl fun i hi => (ite_eq_left hi).symm
      infer_instance
    have h := (hA.mul_left t).add hs
    refine hasSum_le (fun i => ?_) hB h
    change a i ^ 2 ≤ t * a i + if i ∈ s then a i ^ 2 else 0
    split_ifs with h
    · exact le_add_of_nonneg_left (mul_nonneg ht.le (ha i))
    · rw [add_zero, sq]
      exact mul_le_mul_of_nonneg_right (lt_of_not_ge (mt (hm i).mpr h)).le (ha i)
  have hr : t*A = B/2 := by unfold t; field_simp
  have hlo : B/2 ≤ ∑ i ∈ s, a i^2 := by linarith
  have hup : ∑ i ∈ s, (a i^2)^2 ≤ C :=
    hC.summable.sum_le_tsum s (fun _ _ => sq_nonneg _) |>.trans_eq hC.tsum_eq
  have hh := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => a i^2)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hh
  have hsq := (pow_le_pow_left₀ (by positivity) hlo 2).trans
    (hh.trans (mul_le_mul_of_nonneg_left hup (by positivity)))
  nlinarith only [hsq]

end CompactSpectral

namespace IntegralKernel

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem parseval_integral {ι : Type*} (b : HilbertBasis ι ℝ (Hilbert μ))
    (K : C(X × X, ℝ)) :
    HasSum (fun i => ‖operator μ K (b i)‖ ^ 2)
      (∫ p, K p ^ 2 ∂μ.prod μ) := by
  let S := sectionMap μ K
  let f (i : ι) : C(X, ℝ) := ⟨fun x => ⟪S x, b i⟫_ℝ ^ 2, by fun_prop⟩
  let F : C(X, ℝ) := ⟨fun x => ‖S x‖ ^ 2, by fun_prop⟩
  have h : HasSum f F := by
    refine ContinuousMap.tendsto_of_monotone_of_pointwise (F := fun s : Finset ι => ∑ i ∈ s, f i)
      ?_ ?_
    · intro s t hst x
      change (∑ i ∈ s, f i) x ≤ (∑ i ∈ t, f i) x
      simp only [ContinuousMap.sum_apply]
      exact Finset.sum_le_sum_of_subset_of_nonneg hst fun i _ _ => sq_nonneg ⟪S x, b i⟫_ℝ
    · intro x
      simp only [ContinuousMap.sum_apply]
      change HasSum (fun i => ⟪S x, b i⟫_ℝ ^ 2) (‖S x‖ ^ 2)
      convert! b.hasSum_inner_mul_inner (S x) (S x) using 1
      · funext i
        rw [sq, real_inner_comm (S x) (b i)]
      · exact (real_inner_self_eq_norm_sq _).symm
  have hf (i : ι) : integralMap μ (f i) = ‖operator μ K (b i)‖ ^ 2 := by
    rw [integralMap_apply, ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 μ ℝ (toContinuous μ K (b i))] with x hx
    change ⟪S x, b i⟫_ℝ ^ 2 =
      (operator μ K (b i)) x * (operator μ K (b i)) x
    exact (sq _).trans (congrArg (fun z : ℝ => z*z) hx.symm)
  have hF : integralMap μ F = ∫ p, K p ^ 2 ∂μ.prod μ := by
    rw [integralMap_apply, integral_prod _ (integrable_continuous_fun _ (by fun_prop))]
    apply integral_congr_ae
    filter_upwards with x
    change ‖S x‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (K.curry x)] with y hy
    change S x y * S x y = K (x,y) ^ 2
    exact (congrArg (fun z : ℝ => z*z) hy).trans (sq _).symm
  simpa only [Function.comp_def,hf,hF] using h.mapL (integralMap μ)

theorem kernelPower_symmetric (K : C(X × X, ℝ)) (hs : ∀ x y, K (x,y) = K (y,x)) (n : ℕ) :
    ∀ x y, kernelPower μ K n (x,y) = kernelPower μ K n (y,x) := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    intro x y
    rw [kernelPower_succ]
    change _ = column (kernelPower μ K (n+1)) x y
    rw [kernelPower_column, ← kernelPower_operator, continuousOperator_apply]
    apply integral_congr_ae
    filter_upwards with z
    change K (x,z) * kernelPower μ K n (z,y) = kernelPower μ K n (y,z) * K (z,x)
    rw [hs x, ih z, mul_comm]

theorem section_succ (K : C(X × X, ℝ)) (hs : ∀ x y, K (x,y) = K (y,x)) (n : ℕ) (x : X) :
    sectionMap μ (kernelPower μ K (n+1)) x = operator μ K (sectionMap μ (kernelPower μ K n) x) := by
  change ContinuousMap.toLp 2 μ ℝ ((kernelPower μ K (n+1)).curry x) =
    operator μ K (ContinuousMap.toLp 2 μ ℝ ((kernelPower μ K n).curry x))
  rw [operator_toLp]
  apply congrArg
  ext y
  rw [continuousOperator_apply]
  change kernelPower μ K (n+1) (x,y) = _
  rw [kernelPower_symmetric μ K hs, kernelPower_succ]
  apply integral_congr_ae
  filter_upwards with z
  exact congrArg (K (y,z) * ·) (kernelPower_symmetric μ K hs n z x)

theorem power_on_vector (K : C(X × X, ℝ)) (hs : ∀ x y, K (x,y) = K (y,x))
    {v : Hilbert μ} {e : ℝ} (he : operator μ K v = e • v) (n : ℕ) :
    operator μ (kernelPower μ K n) v = e^(n+1) • v := by
  induction n with
  | zero => simpa [kernelPower] using he
  | succ n ih =>
    have h : toContinuous μ (kernelPower μ K (n+1)) v =
        e • toContinuous μ (kernelPower μ K n) v := by
      ext x
      change ⟪sectionMap μ (kernelPower μ K (n+1)) x, v⟫_ℝ =
        e * ⟪sectionMap μ (kernelPower μ K n) x, v⟫_ℝ
      rw [section_succ μ K hs]
      have hsym (w : Hilbert μ) : ⟪operator μ K w, v⟫_ℝ = ⟪w, operator μ K v⟫_ℝ :=
        symmetric_operator μ K hs w v
      rw [hsym, he, real_inner_smul_right]
    change BoundedContinuousFunction.toLp 2 μ ℝ (toContinuous μ (kernelPower μ K (n+1)) v) = _
    rw [h, map_smul]
    change e • operator μ (kernelPower μ K n) v = _
    rw [ih, smul_smul, pow_succ' e (n+1)]

/-- At every even extent the full cycle partition function is a convergent
sum of powers of the same eigenvalues, with multiplicities. -/
theorem even_trace (K : C(X × X, ℝ)) (hs : ∀ x y, K (x,y) = K (y,x)) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℝ (Hilbert μ)) (e : ι → ℝ),
      (∀ i, operator μ K (b i) = e i • b i) ∧
      ∀ n : ℕ, HasSum (fun i => (e i) ^ (2*(n+1))) (cycleIntegral μ K n n 1) := by
  obtain ⟨ι, b, e, he⟩ := CompactSpectral.exists_eigenbasis (operator μ K)
    (compact_operator μ K) (symmetric_operator μ K hs)
  refine ⟨ι, b, e, he, fun n => ?_⟩
  have hh (i : ι) : ‖operator μ (kernelPower μ K n) (b i)‖ ^ 2 = (e i)^(2*(n+1)) := by
    rw [power_on_vector μ K hs (he i), norm_smul, b.orthonormal.1, mul_one, Real.norm_eq_abs,
        sq_abs, ← pow_mul, mul_comm]
  have hl : cycleIntegral μ K n n 1 = ∫ p, kernelPower μ K n p ^ 2 ∂μ.prod μ := by
    apply integral_congr_ae
    filter_upwards with p
    rw [ContinuousMap.one_apply, one_mul, kernelPower_symmetric μ K hs n p.2, sq]
  rw [hl]
  simpa only [hh] using parseval_integral μ b (kernelPower μ K n)

end IntegralKernel
namespace WilsonCompact

open StrongCouplingTransferGap.WilsonFinite
open StrongCouplingTwist (holonomy)
open StrongCouplingTransferGap.Rectangular (Link wilsonDensity)

variable {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (ν₀ : Measure E) [IsProbabilityMeasure ν₀]

/-- Cylinder partition function with actual time extent T + 3. -/
def partition (d L : ℕ) (ψ : E → ℝ) (β : ℝ) (T : ℕ) : ℝ :=
  (∫ ω : Link d T L → E,
    wilsonDensity (d := d) (v := (T, L)) (ψ ∘ holonomy) β ω
      ∂Measure.pi (fun _ => ν₀)).re

theorem partition_cycle (d L : ℕ) (ψ : E → ℝ) (hψ : Continuous ψ) (β : ℝ) (T n : ℕ)
    (ht : T+3 = 2*(n+1)) :
    partition ν₀ d L ψ β T =
      IntegralKernel.cycleIntegral (sliceMeasure ν₀ d L) (kernel ν₀ ψ hψ β) n n 1 := by
  have hz := integral_wilson_eq_cycle (d := d) (L := L) (T := T) ν₀ ψ hψ β 1
  simp only [ContinuousMap.one_apply, Complex.ofReal_one, one_mul] at hz
  have hc := ProductMeasure.integral_cycle_length (sliceMeasure ν₀ d L) (kernel ν₀ ψ hψ β)
    n n (show T+3 = (n+1)+(n+1) by omega) 1
  simp only [ContinuousMap.one_apply, one_mul] at hc
  unfold partition
  rw [hz, Complex.ofReal_re, hc]

/-- One basis simultaneously represents the actual Wilson partitions of
every even time extent at this spatial volume and coupling. -/
theorem even_wilson_trace (d L : ℕ) (ψ : E → ℝ) (hψ : Continuous ψ) (β : ℝ)
    (hclass : ∀ g h, ψ (g * h * g⁻¹) = ψ h) (hinv : ∀ g, ψ g⁻¹ = ψ g)
    (hν : ν₀.map Inv.inv = ν₀) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℝ (IntegralKernel.Hilbert (sliceMeasure ν₀ d L)))
      (e : ι → ℝ), (∀ i, transfer ν₀ ψ hψ β (b i) = e i • b i) ∧
        ∀ T n : ℕ, T+3 = 2*(n+1) →
          HasSum (fun i => (e i) ^ (T+3)) (partition ν₀ d L ψ β T) := by
  obtain ⟨ι, b, e, he, ht⟩ := IntegralKernel.even_trace (sliceMeasure ν₀ d L)
    (kernel ν₀ ψ hψ β) (kernel_symmetric ν₀ ψ hψ β hclass hinv hν)
  refine ⟨ι, b, e, he, fun T n h => ?_⟩
  rw [partition_cycle ν₀ d L ψ hψ β T n h, h]
  exact ht n

theorem partition_pos (d L : ℕ) (ψ : E → ℝ) (hψ : Continuous ψ) (β : ℝ) (T : ℕ) :
    0 < partition ν₀ d L ψ β T := by
  have hz := integral_wilson_eq_cycle (d := d) (L := L) (T := T) ν₀ ψ hψ β 1
  simp only [ContinuousMap.one_apply, Complex.ofReal_one, one_mul] at hz
  unfold partition
  rw [hz, Complex.ofReal_re]
  obtain ⟨a, ha, hk⟩ := kernel_uniformly_positive (d := d) (L := L) ν₀ ψ hψ β
  let μ := Measure.pi (fun _ : ZMod (T+3) => sliceMeasure ν₀ d L)
  have hc : Continuous (fun U : ZMod (T+3) → State E d L =>
      ∏ t, kernel ν₀ ψ hψ β (U t, U (t + 1))) := by fun_prop
  refine lt_of_lt_of_le (b := ∫ _ : ZMod (T+3) → State E d L,
      (∏ _ : ZMod (T+3), a) ∂μ) ?_ ?_
  · simpa only [integral_const, probReal_univ, one_smul] using
      (Finset.prod_pos (s := Finset.univ) (fun _ _ => ha) : 0 < ∏ _ : ZMod (T+3), a)
  · exact integral_mono (integrable_const _) (IntegralKernel.integrable_continuous_fun μ hc)
      (fun U => Finset.prod_le_prod₀ (fun _ _ => ha.le) fun _ _ => hk _ _)

/-- Count slow modes directly from Wilson cylinders of lengths t, 2t and 4t.
The Hilbert basis counts eigenvalue multiplicities. -/
theorem wilson_slow_modes (d L : ℕ) (ψ : E → ℝ) (hψ : Continuous ψ) (β : ℝ)
    (hclass : ∀ g h, ψ (g * h * g⁻¹) = ψ h) (hinv : ∀ g, ψ g⁻¹ = ψ g)
    (hν : ν₀.map Inv.inv = ν₀) (t : ℕ) (heven : Even (t+3)) :
    let Z := partition ν₀ d L ψ β
    ∃ (ι : Type u) (b : HilbertBasis ι ℝ (IntegralKernel.Hilbert (sliceMeasure ν₀ d L)))
      (e : ι → ℝ) (s : Finset ι),
      (∀ i, transfer ν₀ ψ hψ β (b i) = e i • b i) ∧
      (∀ i ∈ s, Z (2*t+3)/(2*Z t) ≤ e i ^ (t+3)) ∧
      Z (2*t+3)^2 ≤ 4*s.card*Z (4*t+9) ∧
      (∀ i, (e i^(t+3))^4 ≤ Z (4*t+9)) := by
  intro Z
  obtain ⟨ι, b, e, he, htr⟩ := even_wilson_trace ν₀ d L ψ hψ β hclass hinv hν
  obtain ⟨k, hk⟩ := heven
  have hp (i : ι) : 0 ≤ e i^(t+3) := by
    rw [hk, pow_add]
    exact mul_self_nonneg _
  have h1 := htr t (k-1) (by omega)
  have h2 : HasSum (fun i => (e i ^ (t+3))^2) (Z (2*t+3)) := by
    simp_rw [← pow_mul, show (t+3)*2 = 2*t+3+3 by omega]
    exact htr (2*t+3) (t+2) (by omega)
  have h4 : HasSum (fun i => ((e i ^ (t+3))^2)^2) (Z (4*t+9)) := by
    simp_rw [← pow_mul, show (t+3)*2*2 = 4*t+9+3 by omega]
    exact htr (4*t+9) (2*t+5) (by omega)
  obtain ⟨s, hs, hcard⟩ := CompactSpectral.many_large _ hp h1 h2 h4
    (partition_pos ν₀ d L ψ hψ β _) (partition_pos ν₀ d L ψ hψ β _)
  refine ⟨ι, b, e, s, he, hs, hcard, fun i => ?_⟩
  rw [show (4:ℕ) = 2*2 by decide, pow_mul]
  exact (h4.summable.le_tsum i (fun _ _ => sq_nonneg _)).trans_eq h4.tsum_eq

end WilsonCompact

end Mettapedia.QuantumTheory.YangMills.CompactTransferGap
