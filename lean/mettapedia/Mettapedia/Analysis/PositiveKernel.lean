import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Real positive kernels and averages

Positivity on all finite matrices passes to double integrals. The
proof averages the finite quadratic inequality on independent samples.
The resulting compression allows simultaneous integration over
additional variables on both sides of a kernel.
-/

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Filter
open scoped Classical InnerProductSpace

namespace Mettapedia.Analysis

def PositiveKernel {X : Type*} (K : X → X → ℝ) : Prop :=
  (Matrix.of K).PosSemidef

namespace PositiveKernel

universe u v
variable {X : Type u} {Y : Type v} {K L : X → X → ℝ}

theorem symm (h : PositiveKernel K) (x y : X) : K x y = K y x :=
  by simpa using (Matrix.IsHermitian.apply h.1 y x)

theorem form (h : PositiveKernel K) {ι : Type*} [Fintype ι] (u : ι → X) (a : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * K (u i) (u j) * a j := by
  have hh := ((show (Matrix.of K).PosSemidef from h).submatrix u).dotProduct_mulVec_nonneg a
  simpa only [dotProduct,Pi.star_apply,star_trivial,Matrix.mulVec,
    Matrix.submatrix_apply,Matrix.of_apply,mul_sum, mul_assoc] using hh

theorem of_form (hs : ∀ x y, K x y = K y x)
    (h : ∀ (ι : Type u) [Fintype ι] (u : ι → X) (a : ι → ℝ),
       0 ≤ ∑ i, ∑ j, a i * K (u i) (u j) * a j) : PositiveKernel K := by
  refine ⟨Matrix.IsHermitian.ext (fun i j => by simp [hs i j]),fun v => ?_⟩
  simpa only [Finsupp.sum,star_trivial,Matrix.of_apply,← Finset.sum_attach v.support,
    Finset.attach_eq_univ] using h (↥v.support) Subtype.val (fun i => v i)

theorem pull (h : PositiveKernel K) (f : Y → X) :
    PositiveKernel (fun x y => K (f x) (f y)) :=
  (show (Matrix.of K).PosSemidef from h).submatrix f

theorem add (h : PositiveKernel K) (h' : PositiveKernel L) :
    PositiveKernel (fun x y => K x y + L x y) :=
  (show (Matrix.of K).PosSemidef from h).add h'

theorem mul (h : PositiveKernel K) (h' : PositiveKernel L) :
    PositiveKernel (fun x y => K x y * L x y) :=
  (show (Matrix.of K).PosSemidef from h).hadamard h'

theorem outer (f : X → ℝ) : PositiveKernel (fun x y => f x * f y) := by
  refine of_form (fun _ _ => mul_comm _ _) ?_
  intro ι _ u a
  convert! mul_self_nonneg (∑ i, a i * f (u i)) using 1
  simp only [sum_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem one : PositiveKernel (fun _ _ : X => (1:ℝ)) := by
  simpa using outer (fun _ : X => (1:ℝ))

theorem prod {ι : Type*} (s : Finset ι) (f : ι → X → X → ℝ)
    (h : ∀ i ∈ s, PositiveKernel (f i)) :
    PositiveKernel (fun x y => ∏ i ∈ s, f i x y) := by
  induction s using Finset.induction_on with
  | empty => simpa using (one (X := X))
  | @insert i s hi ih =>
    simp_rw [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem scale (h : PositiveKernel K) {c : ℝ} (hc : 0 ≤ c) :
    PositiveKernel (fun x y => c * K x y) :=
  (show (Matrix.of K).PosSemidef from h).smul hc

theorem pow (h : PositiveKernel K) (n : ℕ) :
    PositiveKernel (fun x y => (K x y)^n) := by
  induction n with
  | zero => simpa using (one (X := X))
  | succ n ih =>
    simp_rw [pow_succ]
    exact ih.mul h

theorem exp (h : PositiveKernel K) : PositiveKernel (fun x y => Real.exp (K x y)) := by
  refine of_form (fun x y => congrArg Real.exp (h.symm x y)) ?_
  intro ι _ u a
  apply ge_of_tendsto (x := atTop) (f := fun n : ℕ =>
    ∑ i, ∑ j, a i * (1 + K (u i) (u j)/n)^n * a j)
  · exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((Real.tendsto_one_add_div_pow_exp _).const_mul _).mul_const _
  · filter_upwards with n
    have hh := ((one.add (h.scale (inv_nonneg.mpr (Nat.cast_nonneg n)))).pow n).form u a
    simpa only [div_eq_inv_mul] using hh

theorem gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : X → E) :
    PositiveKernel (fun x y => ⟪f x,f y⟫_ℝ) := by
  refine of_form (fun _ _ => real_inner_comm _ _) ?_
  intro ι _ u a
  have hh := real_inner_self_nonneg (x := ∑ i, a i • f (u i))
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right] at hh
  rw [sum_comm] at hh
  simpa only [mul_assoc,mul_comm,mul_left_comm] using hh

variable [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem sample_pair {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    MeasurePreserving (fun u : Fin n → X => (u i,u j)) (Measure.pi (fun _ => μ)) (μ.prod μ) := by
  let m (_ : Fin n) := μ
  have hi := measurePreserving_eval m i
  have hj := measurePreserving_eval m j
  have hp := (ProbabilityTheory.iIndepFun_pi (μ := m)
    (X := fun _ => id) (fun _ => aemeasurable_id)).indepFun hij
  refine ⟨by fun_prop,?_⟩
  have he := hp.map_prod_eq_prod_map_map hi.measurable.aemeasurable hj.measurable.aemeasurable
  simp only [hi.map_eq,hj.map_eq] at he
  exact he

private theorem compact_int {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] [CompactSpace Z] (ν : Measure Z) [IsFiniteMeasure ν]
    {f : Z → ℝ} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The terms from equal indices have weight one over the sample
size. All other terms have the product law. -/
theorem integral_nonneg (h : PositiveKernel K) (hc : Continuous (Function.uncurry K)) :
    0 ≤ ∫ p, K p.1 p.2 ∂μ.prod μ := by
  let d := ∫ x, K x x ∂μ
  let J := ∫ p, K p.1 p.2 ∂μ.prod μ
  have hh (n : ℕ) : 0 ≤ d + n * J := by
    let π : Measure (Fin (n+1) → X) := Measure.pi (fun _ => μ)
    let w (i j : Fin (n+1)) (u : Fin (n+1) → X) := K (u i) (u j)
    have hw (i j) : Continuous (w i j) :=
      hc.comp (show Continuous (fun u : Fin (n+1) → X => (u i,u j)) by fun_prop)
    have he (i j) : (∫ u, w i j u ∂π) = J + if i = j then d-J else 0 := by
      by_cases hij : i = j
      · subst j
        have hm := measurePreserving_eval (fun _ : Fin (n+1) => μ) i
        have hd : Continuous (fun x => K x x) :=
          hc.comp (show Continuous (fun x : X => (x,x)) by fun_prop)
        have hi := integral_map (μ := π) hm.measurable.aemeasurable hd.aestronglyMeasurable
        rw [hm.map_eq] at hi
        rw [ite_eq_left rfl,add_sub_cancel]
        exact hi.symm
      · have hm := sample_pair μ i j hij
        have hi := integral_map (μ := π) hm.measurable.aemeasurable hc.aestronglyMeasurable
        rw [hm.map_eq] at hi
        rw [ite_eq_right hij,add_zero]
        exact hi.symm
    have hu : 0 ≤ ∫ u, ∑ i, ∑ j, w i j u ∂π :=
      MeasureTheory.integral_nonneg (fun u => by simpa [w] using h.form u (fun _ => 1))
    have hr (i : Fin (n+1)) : (∫ u, ∑ j, w i j u ∂π) = d + n * J := by
      rw [integral_finsetSum _ (fun j _ => compact_int π (hw i j))]
      simp [he,sum_add_distrib]
      ring
    rw [integral_finsetSum _ (fun i _ =>
      compact_int π (continuous_finsetSum _ (fun j _ => hw i j)))] at hu
    simp only [hr,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
    exact nonneg_of_mul_nonneg_right hu (by positivity)
  change 0 ≤ J
  by_contra! hJ
  obtain ⟨n,hn⟩ := exists_nat_gt (d/(-J))
  have hk := (div_lt_iff₀ (neg_pos.mpr hJ)).mp hn
  linarith only [hk,hh n]

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [SecondCountableTopology X] [MeasurableSpace X] in
theorem finite_contraction {G : Y × X → Y × X → ℝ} (h : PositiveKernel G)
    {ι : Type*} [Fintype ι] (u : ι → Y) (a : ι → ℝ) :
    PositiveKernel (fun x y => ∑ i, ∑ j, a i * G (u i,x) (u j,y) * a j) := by
  apply of_form
  · intro x y
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
      rw [h.symm (u i,x)]
      ring
  intro κ _ v b
  have hh := h.form (fun p : κ × ι => (u p.2,v p.1)) (fun p => b p.1 * a p.2)
  rw [Fintype.sum_prod_type] at hh
  simp_rw [Fintype.sum_prod_type] at hh
  refine hh.trans_eq (sum_congr rfl ?_)
  intro k _
  rw [sum_comm]
  simp only [mul_sum,sum_mul]
  exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Average with two independent copies of the same extra variable.
The kernel need only be continuous in the two integrated arguments. -/
theorem average {G : Y × X → Y × X → ℝ} (h : PositiveKernel G)
    (hc : ∀ i j, Continuous fun p : X × X => G (i,p.1) (j,p.2)) :
    PositiveKernel (fun i j => ∫ p, G (i,p.1) (j,p.2) ∂μ.prod μ) := by
  apply of_form
  · intro i j
    rw [integral_prod _ (compact_int _ (hc i j)),
      integral_prod_symm _ (compact_int _ (hc j i))]
    exact integral_congr_ae (ae_of_all _ fun _ =>
      integral_congr_ae (ae_of_all _ fun _ => h.symm _ _))
  intro ι _ u a
  let f (i j : ι) (p : X × X) := a i * G (u i,p.1) (u j,p.2) * a j
  have hf (i j) : Continuous (f i j) :=
    (continuous_const.mul (hc _ _)).mul continuous_const
  have hr (i) : Continuous (fun p => ∑ j, f i j p) :=
    continuous_finsetSum _ (fun j _ => hf i j)
  have he : 0 ≤ ∫ p, ∑ i, ∑ j, f i j p ∂μ.prod μ :=
    integral_nonneg μ (h.finite_contraction u a)
      (continuous_finsetSum _ (fun i _ => hr i))
  rw [integral_finsetSum _ (fun i _ => compact_int _ (hr i))] at he
  refine he.trans_eq (sum_congr rfl fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => compact_int _ (hf i j))]
  simp only [f, integral_mul_const, integral_const_mul]

end PositiveKernel
end Mettapedia.Analysis
