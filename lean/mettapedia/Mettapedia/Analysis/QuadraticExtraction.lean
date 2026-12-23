import Mettapedia.Analysis.JetPullback
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Quadratic extraction using a nonlinear coordinate

At a reference point, restrict the Hessian to a chosen lift of a
collective coordinate. Pull the resulting quadratic back using the
full coordinate, retaining its higher derivatives. A right inverse
modulo directions annihilated by the Hessian suffices for cancellation.
-/

noncomputable section
set_option autoImplicit false

open Filter Finset Topology
open ContinuousLinearMap

namespace Mettapedia.Analysis.QuadraticExtraction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → ℝ} {K : E → F} {B : F →L[ℝ] F →L[ℝ] ℝ}

def quadratic (B : F →L[ℝ] F →L[ℝ] ℝ) (K : E → F) (x : E) :=
  (1 / 2 : ℝ) * B (K x) (K x)

def tensor (f : E → ℝ) (A : F →L[ℝ] E) : F →L[ℝ] F →L[ℝ] ℝ :=
  (fderiv ℝ (fderiv ℝ f) 0).bilinearComp A A

def residual (f : E → ℝ) (A : F →L[ℝ] E) (K : E → F) (x : E) :=
  f x - f 0 - quadratic (tensor f A) K x

theorem reconstruction (f : E → ℝ) (A : F →L[ℝ] E) (K : E → F) (x : E) :
    f x = f 0 + quadratic (tensor f A) K x + residual f A K x := by
  unfold residual
  abel

theorem tensor_symm (hf : ContDiff ℝ 2 f) (A : F →L[ℝ] E) (x y : F) :
    tensor f A x y = tensor f A y x :=
  (hf.contDiffAt (x := 0)).isSymmSndFDerivAt (by simp) |>.eq _ _

theorem smooth {n : WithTop ENat} (B : F →L[ℝ] F →L[ℝ] ℝ) (hk : ContDiff ℝ n K) :
    ContDiff ℝ n (quadratic B K) :=
  contDiff_const.mul ((B.contDiff.comp hk).clm_apply hk)

theorem derivative (hB : ∀ x y, B x y = B y x) (hk : Differentiable ℝ K) :
    fderiv ℝ (quadratic B K) = fun x => ((B ∘ K) x).comp (fderiv ℝ K x) := by
  funext x
  change fderiv ℝ (fun y => (1/2:ℝ) • (B ∘ K) y (K y)) x = _
  rw [fderiv_fun_const_smul ((B.differentiable.comp hk x).clm_apply (hk x)),
    fderiv_clm_apply (B.differentiable.comp hk x) (hk x),
    fderiv_comp _ (B.differentiable _) (hk _), B.fderiv]
  ext u
  simp only [Function.comp_apply,smul_apply,add_apply,comp_apply,flip_apply,smul_eq_mul]
  rw [hB (fderiv ℝ K x u)]
  ring

theorem second (hB : ∀ x y, B x y = B y x) (hk : ContDiff ℝ 2 K) (h0 : K 0 = 0)
    (u v : E) :
    fderiv ℝ (fderiv ℝ (quadratic B K)) 0 u v =
      B (fderiv ℝ K 0 u) (fderiv ℝ K 0 v) := by
  have hd := hk.differentiable (by decide)
  have he := (hk.fderiv_right (m := 1) le_rfl).differentiable (by decide)
  rw [derivative hB hd, fderiv_clm_comp ((B.differentiable.comp hd) 0) (he 0),
    fderiv_comp _ (B.differentiable _) (hd _), B.fderiv]
  simp [h0]

private lemma residual_fderiv (hf : ContDiff ℝ 2 f) (A : F →L[ℝ] E) (hk : ContDiff ℝ 2 K) :
    fderiv ℝ (residual f A K) = fderiv ℝ f - fderiv ℝ (quadratic (tensor f A) K) := by
  have hd := hf.differentiable (by decide)
  have he := (smooth (tensor f A) hk).differentiable (by decide)
  funext x
  have hx : DifferentiableAt ℝ (fun _ : E => f 0) x := differentiableAt_const _
  have hx' : DifferentiableAt ℝ (fun y => f y - f 0) x := (hd x).sub hx
  unfold residual
  rw [fderiv_fun_sub hx' (he x),fderiv_fun_sub (hd x) hx]
  simp

theorem residual_origin (hf : ContDiff ℝ 2 f) (A : F →L[ℝ] E)
    (hk : ContDiff ℝ 2 K) (h0 : K 0 = 0) :
    residual f A K 0 = 0 ∧ fderiv ℝ (residual f A K) 0 = fderiv ℝ f 0 := by
  rw [residual_fderiv hf A hk, derivative (tensor_symm hf A) (hk.differentiable (by decide))]
  simp [residual,quadratic,h0]

theorem residual_hessian (hf : ContDiff ℝ 2 f) (A : F →L[ℝ] E)
    (hk : ContDiff ℝ 2 K) (h0 : K 0 = 0) (u v : E) :
    fderiv ℝ (fderiv ℝ (residual f A K)) 0 u v =
      fderiv ℝ (fderiv ℝ f) 0 u v -
        tensor f A (fderiv ℝ K 0 u) (fderiv ℝ K 0 v) := by
  have hd := (hf.fderiv_right (m := 1) le_rfl).differentiable (by decide)
  have he := ((smooth (tensor f A) hk).fderiv_right (m := 1) le_rfl).differentiable (by decide)
  rw [residual_fderiv hf A hk, fderiv_sub (hd 0) (he 0),sub_apply,sub_apply,
    second (tensor_symm hf A) hk h0]

/-- Every test vector may differ from its reconstruction by an
infinitesimal gauge transformation. The two arguments need not
belong to the same test space. -/
theorem cancel (hf : ContDiff ℝ 2 f) (A : F →L[ℝ] E)
    (hk : ContDiff ℝ 2 K) (h0 : K 0 = 0) (u v : E)
    (hu : ∀ w, fderiv ℝ (fderiv ℝ f) 0 (u - A (fderiv ℝ K 0 u)) w = 0)
    (hv : ∀ w, fderiv ℝ (fderiv ℝ f) 0 (v - A (fderiv ℝ K 0 v)) w = 0) :
    fderiv ℝ (fderiv ℝ (residual f A K)) 0 u v = 0 := by
  let H := fderiv ℝ (fderiv ℝ f) 0
  have hs : ∀ x y, H x y = H y x := (hf.contDiffAt (x := 0)).isSymmSndFDerivAt (by simp) |>.eq
  simp only [map_sub,sub_apply,sub_eq_zero] at hu hv
  rw [residual_hessian hf A hk h0 u v,sub_eq_zero,hu v]
  exact (hs _ _).trans ((hv _).trans (hs _ _))

/-- Extraction is a projection provided the linearized coordinate
recovers every lifted collective mode. -/
theorem tensor_residual (hf : ContDiff ℝ 2 f) (A : F →L[ℝ] E)
    (hk : ContDiff ℝ 2 K) (h0 : K 0 = 0)
    (hr : ∀ v, fderiv ℝ K 0 (A v) = v) :
    tensor (residual f A K) A = 0 := by
  ext u v
  exact cancel hf A hk h0 (A u) (A v) (by simp [hr]) (by simp [hr])

theorem tensor_bound (f : E → ℝ) (A : F →L[ℝ] E) {C L : ℝ}
    (hc : ‖iteratedFDeriv ℝ 2 f 0‖ ≤ C) (ha : ‖A‖ ≤ L) :
    ‖tensor f A‖ ≤ C * L^2 := by
  rw [← JetPullback.hessian_norm] at hc
  have hc' := (norm_nonneg (fderiv ℝ (fderiv ℝ f) 0)).trans hc
  have hl := (norm_nonneg _).trans ha
  apply opNorm_le_bound _ (by positivity)
  intro x
  apply opNorm_le_bound _ (by positivity)
  intro y
  rw [tensor,bilinearComp_apply]
  refine ((fderiv ℝ (fderiv ℝ f) 0 (A x)).le_of_opNorm_le
    ((fderiv ℝ (fderiv ℝ f) 0).le_of_opNorm_le hc (A x)) (A y)).trans ?_
  calc
    _ ≤ C * (L * ‖x‖) * (L * ‖y‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (A.le_of_opNorm_le ha x) hc')
        (A.le_of_opNorm_le ha y) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- All orders of the quadratic counterterm, including the direct
derivatives of the nonlinear collective coordinate. -/
theorem quadratic_bound {n k : ℕ} (h : k ≤ n) {C L t : ℝ} (hl : 0 ≤ L) (ht : 0 ≤ t)
    (hb : ‖B‖ ≤ C) (hk : ContDiff ℝ n K) (x : E)
    (hK : ∀ i : ℕ, i ≤ k → ‖iteratedFDeriv ℝ i K x‖ ≤ L^i * t) :
    ‖iteratedFDeriv ℝ k (quadratic B K) x‖ ≤ (1/2) * C * (2*L)^k * t^2 := by
  have hc := (norm_nonneg B).trans hb
  have hk' : (k : WithTop ENat) ≤ n := by exact_mod_cast h
  have hq : ContDiff ℝ k (fun y => B (K y) (K y)) :=
    ((B.contDiff.comp hk).clm_apply hk).of_le hk'
  change ‖iteratedFDeriv ℝ k ((1/2:ℝ) • (fun y => B (K y) (K y))) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply hq.contDiffAt,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  apply le_trans (mul_le_mul_of_nonneg_left (B.norm_iteratedFDeriv_le_of_bilinear hk hk x hk')
    (by norm_num : (0:ℝ) ≤ 1/2))
  rw [mul_assoc (1/2:ℝ) C, mul_assoc (1/2:ℝ), mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul hb _ (by positivity) hc
  rw [two_mul, add_pow, sum_mul]
  apply sum_le_sum
  intro i hi
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (hK i (Nat.le_of_lt_succ (mem_range.mp hi))) (by positivity))
    (hK (k-i) (Nat.sub_le ..)) (norm_nonneg _) (by positivity)) ?_
  exact le_of_eq (by ring)

/-- The test chart may differ from the chart at the reference point.
If the coordinate has size t through the tested order, then it pays
the entire inverse-square cost of the Hessian on the lift. -/
theorem subtraction_bound {n k : ℕ} (h : k ≤ n) {C L t M c : ℝ} (hl : 1 ≤ 2*L) (ht : 0 < t)
    (hc : ‖c‖ ≤ C) (hb : ‖B‖ ≤ M/t^2)
    (hf : ContDiff ℝ n f) (hk : ContDiff ℝ n K) (x : E)
    (hF : ‖iteratedFDeriv ℝ k f x‖ ≤ C)
    (hK : ∀ i : ℕ, i ≤ k → ‖iteratedFDeriv ℝ i K x‖ ≤ L^i * t) :
    ‖iteratedFDeriv ℝ k (fun y => f y - c - quadratic B K y) x‖ ≤
      2*C + (1/2) * M * (2*L)^n := by
  have hp := (norm_nonneg c).trans hc
  have hm : 0 ≤ M := by
    have hb' := (le_div_iff₀ (by positivity : 0 < t ^ 2)).mp hb
    exact le_trans (by positivity) hb'
  have hk' : (k : WithTop ENat) ≤ n := by exact_mod_cast h
  have h₀ : ‖iteratedFDeriv ℝ k (fun _ : E => c) x‖ ≤ C := by
    by_cases h0 : k = 0
    · rw [h0,norm_iteratedFDeriv_zero]
      exact hc
    simpa [iteratedFDeriv_const_of_ne h0] using hp
  have hh := hf.of_le hk'
  have hu : ContDiff ℝ k (fun _ : E => c) := contDiff_const
  change ‖iteratedFDeriv ℝ k (f - (fun _ : E => c) - quadratic B K) x‖ ≤ _
  have hs : ContDiff ℝ k (f - (fun _ : E => c)) := hh.sub hu
  rw [iteratedFDeriv_sub_apply hs.contDiffAt ((smooth B hk).of_le hk').contDiffAt,
    iteratedFDeriv_sub_apply hh.contDiffAt hu.contDiffAt]
  refine (norm_sub_le ..).trans (add_le_add
    ((norm_sub_le ..).trans ((add_le_add hF h₀).trans_eq (two_mul _).symm)) ?_)
  refine (quadratic_bound h (by linarith : 0 ≤ L) ht.le hb hk x hK).trans ?_
  calc
    _ = (1/2)*M*(2*L)^k := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl h) (by positivity)

end Mettapedia.Analysis.QuadraticExtraction
