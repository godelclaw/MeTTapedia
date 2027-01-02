import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Comparing nearby logarithmic determinants

Two matrices can have a large common perturbation relative to the scale
of their difference. Strict differentiability of the log determinant at
the identity gives the first term of the difference from the trace alone.
We derive the fourth coefficient for an arbitrary quadratic matrix
pencil and for a cubic correction with differentiable amplitude.
-/

set_option autoImplicit false
noncomputable section
open Matrix Asymptotics Topology Filter
open scoped Matrix.Norms.Elementwise

namespace Mettapedia.Analysis.LogDetVariation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Mat (ι : Type*) := Matrix ι ι ℝ
def cost (X : Mat ι) := Real.log X.det

lemma det_smooth : ContDiff ℝ 1 (fun X : Mat ι => X.det) := by
  simp_rw [Matrix.det_apply']
  change ContDiff ℝ 1 (fun X : ι → ι → ℝ =>
    ∑ σ : Equiv.Perm ι, (↑↑(Equiv.Perm.sign σ) : ℝ) * ∏ i, X (σ i) i)
  fun_prop

theorem cost_strict :
    HasStrictFDerivAt cost (fderiv ℝ cost (1 : Mat ι)) (1 : Mat ι) := by
  apply ContDiffAt.hasStrictFDerivAt_fderiv (n := 1) _ one_ne_zero
  exact det_smooth.contDiffAt.log (by simp)

theorem cost_ray (A : Mat ι) :
    HasDerivAt (fun t : ℝ => cost (1 + t • A)) A.trace 0 := by
  let P := ((1 + (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C).det.divX.divX)
  have he : (fun t : ℝ => (1 + t • A).det) =
      fun t => 1 + A.trace * t + P.eval t * t^2 := funext fun _ => det_one_add_smul _ A
  have hd : HasDerivAt (fun t : ℝ => (1 + t • A).det) A.trace 0 := by
    rw [he]
    simpa using! (((hasDerivAt_id' (0:ℝ)).const_mul A.trace).const_add 1).add
      ((P.hasDerivAt 0).mul ((hasDerivAt_id' (0:ℝ)).pow 2))
  simpa [cost] using hd.log (by simp)

theorem cost_fderiv (A : Mat ι) : fderiv ℝ cost (1 : Mat ι) A = A.trace := by
  have hr : HasDerivAt (fun t : ℝ => 1 + t • A) A 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const A).const_add (1 : Mat ι)
  have h := cost_strict (ι := ι) |>.hasFDerivAt
  have hp : HasFDerivAt cost (fderiv ℝ cost (1 : Mat ι)) (1 + (0:ℝ) • A) := by simpa using h
  exact (HasFDerivAt.comp_hasDerivAt (l := cost) (f := fun t : ℝ => 1 + t • A) 0 hp hr).unique (cost_ray A)

theorem compare {α : Type*} {l : Filter α} {A B : α → Mat ι} {h : α → ℝ} {D : Mat ι}
    (hA : Tendsto A l (𝓝 1)) (hB : Tendsto B l (𝓝 1))
    (hne : ∀ᶠ t in l, h t ≠ 0)
    (hd : Tendsto (fun t => (h t)⁻¹ • (A t - B t)) l (𝓝 D)) :
    Tendsto (fun t => (cost (A t) - cost (B t)) / h t) l (𝓝 D.trace) := by
  have hs : (fun t => A t - B t) =O[l] h := by
    apply IsBigO.of_bound (‖D‖ + 1)
    filter_upwards [hne, hd.norm.eventually (gt_mem_nhds (lt_add_one ‖D‖))] with t hn ht
    rw [norm_smul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr hn), mul_comm] at ht
    exact ht.le
  have ho := ((cost_strict.isLittleO.comp_tendsto
    (hA.prodMk_nhds hB)).trans_isBigO hs).tendsto_div_nhds_zero
  have ht := ((fderiv ℝ cost (1 : Mat ι)).continuous.tendsto D).comp hd
  rw [cost_fderiv] at ht
  have hu := ho.add ht
  rw [zero_add] at hu
  apply hu.congr
  intro t
  simp only [Function.comp_apply, map_smul, smul_eq_mul, div_eq_mul_inv]
  ring!


theorem compare_along {α : Type*} {l : Filter α} {A B : α → Mat ι} {h : α → ℝ}
    {X D : Mat ι} (hx : X.det ≠ 0)
    (hA : Tendsto A l (𝓝 X)) (hB : Tendsto B l (𝓝 X))
    (hne : ∀ᶠ t in l, h t ≠ 0)
    (hd : Tendsto (fun t => (h t)⁻¹ • (A t - B t)) l (𝓝 D)) :
    Tendsto (fun t => (cost (A t) - cost (B t)) / h t) l (𝓝 (X⁻¹ * D).trace) := by
  have hi := nonsing_inv_mul X (isUnit_iff_ne_zero.mpr hx)
  have hc : Continuous (fun Y : Mat ι => Y.det) := continuous_id.matrix_det
  have hne' := (hc.tendsto X).eventually (eventually_ne_nhds hx)
  have hu : X⁻¹.det ≠ 0 := by rw [det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hx
  have ha := hA.const_mul X⁻¹
  have hb := hB.const_mul X⁻¹
  rw [hi] at ha hb
  have hd' := hd.const_mul X⁻¹
  simp only [Matrix.mul_smul, Matrix.mul_sub] at hd'
  apply (compare ha hb hne hd').congr'
  filter_upwards [hA.eventually hne', hB.eventually hne'] with t hat hbt
  simp only [cost, det_mul, Real.log_mul hu hat, Real.log_mul hu hbt, add_sub_add_left_eq_sub]

theorem hasDerivAt_cost {X : ℝ → Mat ι} {D : Mat ι} {x : ℝ} (hd : HasDerivAt X D x)
    (hx : (X x).det ≠ 0) :
    HasDerivAt (fun t => cost (X t)) ((X x)⁻¹ * D).trace x := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have ha : Tendsto (fun t : ℝ => X (x + t)) (𝓝[≠] 0) (𝓝 (X x)) := by
    have hc : ContinuousAt (fun t => X (x + t)) 0 := by
      exact ContinuousAt.comp (by simpa using! hd.continuousAt) (continuous_const.add
        continuous_id).continuousAt
    simpa using hc.continuousWithinAt (s := {0}ᶜ) |>.tendsto
  have ht := compare_along (B := fun _ => X x) (h := id) hx ha tendsto_const_nhds
    self_mem_nhdsWithin (hasDerivAt_iff_tendsto_slope_zero.mp hd)
  simpa only [smul_eq_mul, id, div_eq_inv_mul] using ht

theorem inverse_at_one : ContinuousAt Inv.inv (1 : Mat ι) := by
  apply continuousAt_matrix_inv
  rw [det_one, show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext fun _ => Ring.inverse_eq_inv _]
  exact continuousAt_inv₀ one_ne_zero

def pencil (A B : Mat ι) (t : ℝ) := 1 + t • A + t^2 • B

lemma pencil_deriv (A B : Mat ι) (t : ℝ) :
    HasDerivAt (pencil A B) (A + (2*t) • B) t := by
  simpa only [pencil, one_smul, Nat.cast_ofNat, Nat.sub_one, Nat.pred_succ, pow_one, mul_one]
    using! (((hasDerivAt_id' t).smul_const A).const_add (1 : Mat ι)).fun_add
      (((hasDerivAt_id' t).pow 2).smul_const B)

lemma pencil_limit (A B : Mat ι) : Tendsto (pencil A B) (𝓝 0) (𝓝 1) := by
  simpa [pencil] using! (pencil_deriv A B 0).continuousAt.tendsto

lemma pencil_unit (A B : Mat ι) : ∀ᶠ t in 𝓝 0, (pencil A B t).det ≠ 0 := by
  have h : Continuous (fun Y : Mat ι => Y.det) := continuous_id.matrix_det
  exact ((h.tendsto _).comp (pencil_limit A B)).eventually (eventually_ne_nhds (by simp))

def first (A B : Mat ι) := (2 : ℝ) • B - A * A

def second (A B : Mat ι) := -(A * first A B + B * A)

def third (A B : Mat ι) := -(A * second A B + B * first A B)

lemma derivative_difference (A B : Mat ι) (t : ℝ) (ht : (pencil A B t).det ≠ 0) :
    (pencil A B t)⁻¹ * (A + (2*t) • B) -
      (A + t • first A B + t^2 • second A B) =
    t^3 • ((pencil A B t)⁻¹ * (third A B - t • (B * second A B))) := by
  let L := A + t • first A B + t^2 • second A B
  have he : A + (2*t) • B - pencil A B t * L =
      t^3 • (third A B - t • (B * second A B)) := by
    simp only [pencil, L, third, second, first, add_mul, mul_add, mul_sub,
      mul_neg, smul_mul_assoc, mul_smul_comm, one_mul]
    module
  rw [← Matrix.mul_smul, ← he, Matrix.mul_sub, ← Matrix.mul_assoc,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht), one_mul]

def traceQuartic (A B : Mat ι) :=
  -trace (B * B) / 2 + trace (A * A * B) - trace (A * A * A * A) / 4

theorem third_trace (A B : Mat ι) : trace (third A B) / 4 = traceQuartic A B := by
  have h₁ : trace (A * B * A) = trace (A * A * B) := trace_mul_cycle A B A
  have h₂ : trace (B * A * A) = trace (A * A * B) := by
    rw [Matrix.mul_assoc, trace_mul_comm B]
  simp only [third, second, first, traceQuartic, mul_add, mul_sub,
    mul_neg, mul_smul_comm, ← Matrix.mul_assoc,
    trace_neg, trace_add, trace_sub, trace_smul, smul_eq_mul, h₁, h₂]
  ring

def lower (A B : Mat ι) (t : ℝ) :=
  trace A * t + trace (first A B) / 2 * t^2 + trace (second A B) / 3 * t^3

omit [DecidableEq ι] in
lemma lower_deriv (A B : Mat ι) (t : ℝ) :
    HasDerivAt (lower A B) (trace (A + t • first A B + t^2 • second A B)) t := by
  have h := hasDerivAt_id' t
  refine (((h.const_mul (trace A)).fun_add ((h.pow 2).const_mul (trace (first A B) / 2))).fun_add
    ((h.pow 3).const_mul (trace (second A B) / 3))).congr_deriv ?_
  simp only [trace_add, trace_smul, smul_eq_mul]
  norm_num
  ring

theorem limit_pencil (A B : Mat ι) :
    Tendsto (fun t => (cost (pencil A B t) - lower A B t) / t^4)
      (𝓝[≠] 0) (𝓝 (traceQuartic A B)) := by
  refine HasDerivAt.lhopital_zero_nhdsNE
    (f' := fun t => trace ((pencil A B t)⁻¹ * (A + (2*t) • B)) -
      trace (A + t • first A B + t^2 • second A B))
    (g' := fun t => 4*t^3) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [(pencil_unit A B).filter_mono nhdsWithin_le_nhds] with x hx
    exact (hasDerivAt_cost (pencil_deriv A B x) hx).fun_sub (lower_deriv A B x)
  · filter_upwards with x
    simpa using! (hasDerivAt_id' x).pow 4
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx)
  · have h := (hasDerivAt_cost (pencil_deriv A B 0) (by simp [pencil])).fun_sub
      (lower_deriv A B 0)
    simpa [lower, cost, pencil] using! (h.continuousAt.continuousWithinAt (s := {0}ᶜ)).tendsto
  · simpa using! ((continuousAt_id (x := (0:ℝ))).pow 4).continuousWithinAt (s := {(0:ℝ)}ᶜ)
      |>.tendsto
  · have hi : Tendsto (fun t => (pencil A B t)⁻¹) (𝓝 0) (𝓝 1) := by
      simpa using! inverse_at_one.tendsto.comp (pencil_limit A B)
    have hc : Continuous (fun t : ℝ => third A B - t • (B * second A B)) := by fun_prop
    have ht : Continuous (fun X : Mat ι => trace X) := continuous_id.matrix_trace
    have hh := (ht.tendsto _).comp (hi.mul (hc.tendsto 0))
    simp only [zero_smul, sub_zero, one_mul] at hh
    rw [← third_trace]
    apply ((hh.div_const 4).mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin, (pencil_unit A B).filter_mono nhdsWithin_le_nhds]
      with x hx hu
    have hn : x ≠ 0 := hx
    simp only [Function.comp_apply, ← trace_sub, derivative_difference A B x hu,
      trace_smul, smul_eq_mul]
    field_simp

/-- Fourth coefficient at the origin of a scalar function with zero
constant term. No differentiability of the error away from zero is used. -/
def HasFourth (f : ℝ → ℝ) (q : ℝ) : Prop :=
  ∃ a b c : ℝ, Tendsto (fun t => (f t - (a*t + b*t^2 + c*t^3)) / t^4)
    (𝓝[≠] 0) (𝓝 q)

theorem pencil_fourth (A B : Mat ι) :
    HasFourth (fun t => cost (pencil A B t)) (traceQuartic A B) :=
  ⟨_, _, _, limit_pencil A B⟩

namespace HasFourth

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem congr (h : HasFourth f a) (he : f =ᶠ[𝓝 0] g) : HasFourth g a := by
  obtain ⟨x, y, z, h⟩ := h
  refine ⟨x, y, z, h.congr' ?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with _ hh
  rw [hh]

theorem sub (hf : HasFourth f a) (hg : HasFourth g b) :
    HasFourth (fun t => f t - g t) (a - b) := by
  obtain ⟨x, y, z, hf⟩ := hf
  obtain ⟨X, Y, Z, hg⟩ := hg
  refine ⟨x - X, y - Y, z - Z, (hf.sub hg).congr fun t => ?_⟩
  ring

theorem add (hf : HasFourth f a) (hg : HasFourth g b) :
    HasFourth (fun t => f t + g t) (a + b) := by
  obtain ⟨x, y, z, hf⟩ := hf
  obtain ⟨X, Y, Z, hg⟩ := hg
  refine ⟨x + X, y + Y, z + Z, (hf.add hg).congr fun t => ?_⟩
  ring

theorem const_mul (s : ℝ) (h : HasFourth f a) :
    HasFourth (fun t => s * f t) (s * a) := by
  obtain ⟨x, y, z, h⟩ := h
  refine ⟨s * x, s * y, s * z, (h.const_mul s).congr fun t => ?_⟩
  ring

lemma dilation {s : ℝ} (hs : s ≠ 0) :
    Tendsto (fun t => s*t) (𝓝[≠] (0:ℝ)) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := {(0:ℝ)}ᶜ)
      (tendsto_id.const_mul s : Tendsto (fun t => s*t) (𝓝 (0:ℝ)) (𝓝 (s*0))))
  · filter_upwards [self_mem_nhdsWithin] with _ h
    exact mul_ne_zero hs h

/-- A direct signed test that reads off the fourth coefficient. -/
theorem extract (h : HasFourth f a) :
    Tendsto (fun t => (f (2*t) + f (-(2*t)) - 4*(f t + f (-t))) / (24*t^4))
      (𝓝[≠] 0) (𝓝 a) := by
  obtain ⟨x, y, z, h⟩ := h
  have hd := ((((h.comp (dilation (s := 2) (by norm_num))).add
    (h.comp (dilation (s := -2) (by norm_num)))).const_mul 16).sub
    ((h.add (h.comp (dilation (s := -1) (by norm_num)))).const_mul 4)).div_const 24
  rw [show (16 * (a + a) - 4 * (a + a)) / 24 = a by ring] at hd
  apply hd.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  simp only [Function.comp_apply, neg_mul]
  field_simp
  ring

end HasFourth

theorem cubic_constant (C : Mat ι) :
    Tendsto (fun t : ℝ => (cost (1 + t^3 • C) - trace C * t^3) / t^4)
      (𝓝[≠] 0) (𝓝 0) := by
  have ht := (tendsto_nhdsWithin_of_tendsto_nhds (s := {(0:ℝ)}ᶜ)
    (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)))
  have ht' : Tendsto (fun t : ℝ => t^3) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using! ht.pow 3, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t hn
    exact pow_ne_zero _ hn
  have h := ((((limit_pencil C 0).comp ht').mul (ht.pow 8)).add
    ((ht.pow 2).const_mul (trace (first C 0) / 2))).add
    ((ht.pow 5).const_mul (trace (second C 0) / 3))
  norm_num at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht0
  have hne : t ≠ 0 := ht0
  simp only [pencil, lower, smul_zero, add_zero]
  field_simp
  ring

/-- An off-diagonal or constraint correction beginning at cubic order
contributes the trace of its next term. -/
theorem cubic_fourth {C : ℝ → Mat ι} {D : Mat ι} (hd : HasDerivAt C D 0) :
    HasFourth (fun t => cost (1 + t^3 • C t)) D.trace := by
  have hm : Tendsto (fun t : ℝ => t^3) (𝓝[≠] 0) (𝓝 0) := by
    simpa using! (tendsto_nhdsWithin_of_tendsto_nhds (s := {(0:ℝ)}ᶜ)
      (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0))).pow 3
  have hc : Tendsto C (𝓝[≠] 0) (𝓝 (C 0)) := hd.continuousAt.continuousWithinAt.tendsto
  have ha : Tendsto (fun t : ℝ => 1 + t^3 • C t) (𝓝[≠] 0) (𝓝 1) := by
    simpa using! (hm.smul hc).const_add (1 : Mat ι)
  have hb : Tendsto (fun t : ℝ => 1 + t^3 • C 0) (𝓝[≠] 0) (𝓝 1) := by
    simpa using! (hm.smul_const (C 0)).const_add (1 : Mat ι)
  have he : Tendsto (fun t : ℝ => (t^4)⁻¹ • ((1 + t^3 • C t) - (1 + t^3 • C 0)))
      (𝓝[≠] 0) (𝓝 D) := by
    apply (hasDerivAt_iff_tendsto_slope_zero.mp hd).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : t ≠ 0 := ht
    rw [add_sub_add_left_eq_sub, ← smul_sub, smul_smul, zero_add]
    congr 1
    field_simp
  have hf := (compare ha hb (h := fun t => t^4)
    (by filter_upwards [self_mem_nhdsWithin] with t ht; exact pow_ne_zero _ ht) he).add (cubic_constant (C 0))
  rw [add_zero] at hf
  refine ⟨0, 0, (C 0).trace, hf.congr fun t => ?_⟩
  ring

end Mettapedia.Analysis.LogDetVariation
