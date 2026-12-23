import Mettapedia.QuantumTheory.YangMills.WilsonFourierHessian
import Mettapedia.Analysis.RadialSymbol

/-!
# Paired-grid decrement for the Wilson Fourier Hessian

The fourth response uses the full lattice symbol on the half-open
frequency cube. The removable radial extension determines both the
critical term and the integrability of the lattice correction.
-/

set_option autoImplicit false
noncomputable section

open Matrix Finset Complex MeasureTheory Topology Filter
open Mettapedia.Analysis.EntireResponse Mettapedia.Analysis.LogDetVariation
open Mettapedia.ProbabilityTheory.Spherical
open Mettapedia.Analysis.LatticeQuadrature Mettapedia.Analysis
open scoped ComplexConjugate

namespace Mettapedia.QuantumTheory.YangMills.WilsonPeriodDrift.Fourier

variable (y : ℝ × Space Axis) (i : Axis)

lemma radius_star : conj (atPoint (site y,0) radius) = -atPoint (site y,0) radius := by
  simp only [eval_radius, site, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

lemma phase_star :
    conj (atPoint (site y,0) (phase i)) = atPoint (site y,0) (reversePhase i) := by
  simp only [phase, reversePhase, atPoint_exponential, map_mul, map_neg, ← exp_conj,
    radius_star]
  simp [site]

lemma step_star : conj (atPoint (site y,0) (stepPlus i)) = atPoint (site y,0) (stepMinus i) := by
  by_cases h : atPoint (site y,0) radius = 0
  · have hh := eval_zero (w := (site y,0)) (g := component i) h
    rw [stepPlus, stepMinus, map_mul (atPoint (site y,0)),
      map_mul (atPoint (site y,0)) _ (exprel (-radius * component i)), hh.1, hh.2]
    simp [site]
  have hp := congrArg conj (diff_plus (site y,0) i)
  rw [map_mul, radius_star, map_sub, phase_star, map_one, ← diff_minus (site y,0) i] at hp
  exact mul_left_cancel₀ (neg_ne_zero.mpr h) hp

lemma step_ne_zero (hy : y ∈ band Axis) (hi : y.2 i ≠ 0) :
    atPoint (site y,0) (stepPlus i) ≠ 0 := by
  by_cases hr : y.1 = 0
  · have hz : ((site y,0) : Domain).1.1 = 0 := by simp [site,hr]
    rw [stepPlus, map_mul, (eval_zero (g := component i) hz).1, mul_one]
    simpa [site] using hi
  intro h
  have he := diff_plus (site y,0) i
  rw [h, mul_zero, eq_comm, sub_eq_zero, phase, atPoint_exponential, map_mul, eval_radius,
    eval_component, exp_eq_one_iff] at he
  obtain ⟨k,hk⟩ := he
  have hv : y.1 * y.2 i = k := by
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ (show (2 : ℂ) * ↑Real.pi * I ≠ 0 by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
    rw [ofReal_intCast, ← hk]
    simp only [site, ofReal_mul, ofReal_ofNat]
    ring
  have hn : k ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hr hi (by simpa using hv)
  have hc : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  rw [← hv] at hc
  linarith [hy.2.2 i]

theorem flat_ne_zero (hy : y ∈ band Axis) : flatValue (site y) ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, y.2 i ≠ 0 := by
    by_contra! h
    have hz : y.2 = 0 := by ext i; exact h i
    simpa [hz] using hy.2.1
  let a := fun j => atPoint (site y,0) (stepPlus j)
  have hp : 0 < ∑ j, normSq (a j) :=
    Finset.sum_pos' (fun _ _ => normSq_nonneg _)
      ⟨i,mem_univ i,normSq_pos.mpr (step_ne_zero y i hy hi)⟩
  have he : flatValue (site y) = ↑(∑ j, normSq (a j)) := by
    simp only [flatValue, ← step_star, ofReal_sum, a, Complex.normSq_eq_conj_mul_self]
  rw [he]
  exact ofReal_ne_zero.mpr hp.ne'

variable (x : Fourier.Field)

lemma det_identity (e : R →+* ℂ) (X : Matrix Tangent Tangent R)
    (Y : Matrix Tangent Color R) (Z : Matrix Color Tangent R)
    {c : ℂ} (hu : c ≠ 0) (ha : e.mapMatrix X = c • 1)
    (hi : e.mapMatrix (Z * Y) = c • 1) :
    ∀ D, D = fromBlocks X Y (-Z) (0 : Block R) → e (Matrix.det D) = c ^ 12 := by
  rintro _ rfl
  let A := e.mapMatrix X
  let B := Y.map e
  let C := Z.map e
  have had : A.det = c ^ 12 := by
    unfold A
    rw [ha, det_smul, det_one, mul_one]
    simp [Tangent, Axis, Color]
  have hi' : C * B = c • 1 := Matrix.map_mul.symm.trans hi
  have hd : e.mapMatrix (fromBlocks X Y (-Z) (0 : Block R)) = fromBlocks A B (-C) 0 := by
    ext (i|i) (j|j)
    · rfl
    · rfl
    · exact map_neg e _
    · exact map_zero e
  have hn : IsUnit A.det := by rw [had]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hu)
  let _ : Invertible A := invertibleOfIsUnitDet _ hn
  have hinv : ⅟A = c⁻¹ • (1 : Matrix Tangent Tangent ℂ) := by
    apply invOf_eq_left_inv
    unfold A
    rw [ha, Matrix.smul_mul, Matrix.one_mul, inv_smul_smul₀ hu]
  rw [RingHom.map_det, hd, det_fromBlocks₁₁, hinv, Matrix.neg_mul, Matrix.neg_mul,
    zero_sub, neg_neg, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hi', inv_smul_smul₀ hu,
    det_one, mul_one, had]

/-- At zero background the completed matrix is scalar, and the constraint
Schur complement is precisely the identity. -/
lemma flat_border_det {w : Parameters} (hu : flatValue w ≠ 0) :
    atPoint (w,0) (bordered x).det = (flatValue w)^12 := by
  have h := laplace_flat x w
  rw [laplace_gram] at h
  have hdet := det_identity (atPoint (w,0)) (hessian x) (gaugeColumn x) (gaugeRow x) hu
    (hessian_flat x w) h (bordered x) rfl
  exact hdet

lemma flat_laplace_det (w : Parameters) :
    atPoint (w,0) (laplace x).det = (flatValue w)^3 := by
  rw [RingHom.map_det, laplace_flat, det_smul, det_one, mul_one]
  simp [Color]

def freeEnergy (y : ℝ × Space Axis) (s : ℝ) :=
  ratio (bordered x).det (laplace x).det (site y) (-I*s)

def response := fourthResponse (freeEnergy x)

theorem smooth_response_on_band (hy : y ∈ band Axis) :
    ContDiffAt ℝ 1 (response x) y := by
  have hu := flat_ne_zero y hy
  exact smooth_ratio _ _ site_smooth.contDiffAt
    (by rw [flat_border_det x hu]; exact pow_ne_zero _ hu)
    (by rw [flat_laplace_det]; exact pow_ne_zero _ hu)

lemma response_rotation (hy : y ∈ band Axis) :
    response x y =
      iteratedDeriv 4 (fun t : ℝ => ratio (bordered x).det (laplace x).det (site y) t) 0 / 24 := by
  have hu := flat_ne_zero y hy
  exact congrArg (· / 24) (ratio_rotation _ _
    (by rw [flat_border_det x hu]; exact pow_ne_zero _ hu)
    (by rw [flat_laplace_det]; exact pow_ne_zero _ hu))

variable (p : Ray)

lemma central_band : ((0:ℝ),p.val) ∈ band Axis :=
  ⟨le_rfl, mem_sphere_zero_iff_norm.mp p.property, by simp⟩

lemma real_price {n : Type} [Fintype n] [DecidableEq n] {D : Matrix n n R}
    {B : Matrix n n ℝ} {w : Domain} (h : (atPoint w).mapMatrix D = ofRealHom.mapMatrix B) :
    price D.det w = cost B := by
  rw [price, RingHom.map_det, h, ← RingHom.map_det, ofRealHom_eq_coe,
    Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
  rfl

lemma central_value (t : ℝ) :
    ratio (bordered x).det (laplace x).det (site (0,p.val)) t = vacuum (colors x) p t := by
  have hb := real_price (bordered_origin x p t)
  have hl := real_price (laplace_origin x p t)
  unfold origin at hb hl
  have hm : mass (leading x p t) =
      pencil ((2:ℝ) • velocity (colors x) p) (mass (colors x)) t :=
    wave_gram (colors x) p t
  rw [hm] at hl
  rw [ratio, hb, hl, vacuum, constrained]

lemma normalized_fourth (A B : R) (u : Parameters)
    (ha : atPoint (u,0) A = 1) (hb : atPoint (u,0) B = 1)
    {g : ℝ → ℝ} {a : ℝ} (hg : HasFourth g a)
    (he : ∀ t : ℝ, ratio A B u t = g t) :
    iteratedDeriv 4 (fun t : ℝ => ratio A B u t) 0 / 24 = a := by
  let L : ℝ → Domain := fun t => (u,t)
  have hc : ContDiffAt ℝ 5 L 0 :=
    contDiffAt_const.prodMk Complex.ofRealCLM.contDiff.contDiffAt
  have he' : L 0 = (u,0) := by simp [L]
  symm
  apply HasFourth.eq_iteratedDeriv
  · exact hg.congr (.of_forall fun t => (he t).symm)
  · have h₁ := smooth_price A hc (by rw [he', ha]; exact one_ne_zero)
    have h₂ := smooth_price B hc (by rw [he', hb]; exact one_ne_zero)
    exact ((contDiffAt_const.mul h₁).sub h₂).of_le (by norm_num)
  · simp [ratio, price, ha, hb]

lemma central_flat : flatValue (site (0,p.val)) = 1 := by
  have hh (i : Axis) : atPoint (site (0,p.val),0) (stepMinus i) *
      atPoint (site (0,p.val),0) (stepPlus i) = ((coord i p)^2 : ℝ) := by
    have hz : ((site (0,p.val),0) : Domain).1.1 = 0 := by simp [site]
    obtain ⟨h₁,h₂⟩ := eval_zero (g := component i) hz
    rw [stepMinus, stepPlus, map_mul, map_mul, h₁, h₂]
    simp [site, sq]
  rw [flatValue, sum_congr rfl (fun i _ => hh i), ← ofReal_sum, ray_sum, ofReal_one]

lemma central_border :
    atPoint (site (0,p.val),0) (bordered x).det = 1 := by
  have hh : flatValue (site (0,p.val)) ^ 12 = 1 := by rw [central_flat, one_pow]
  exact (flat_border_det x (w := site (0,p.val)) (flat_ne_zero _ (central_band p))).trans hh

lemma central_laplace :
    atPoint (site (0,p.val),0) (laplace x).det = 1 := by
  rw [flat_laplace_det, central_flat, one_pow]

lemma central_deriv :
    iteratedDeriv 4 (fun t : ℝ => ratio (bordered x).det (laplace x).det (site (0,p.val)) t)
      0 / 24 = integrand (colors x) (defect (colors x)) p :=
  normalized_fourth (bordered x).det (laplace x).det (site (0,p.val))
    (central_border x p) (central_laplace x p)
    (vacuum_fourth (colors x) p) (central_value x p)

theorem central_response :
    response x (0,p.val) = integrand (colors x) (defect (colors x)) p :=
  (response_rotation _ x (central_band p)).trans (central_deriv x p)

/-- Volume-normalized quartic coefficient on the nonzero modes. The
radial weight converts the amplitude back to unscaled link units. -/
def periodQuartic (n : ℕ) :=
  meshSum n (unfolded (response x)) / (2 * Real.pi) ^ 4

theorem lattice_decrement {b : ℕ} (hb : 0 < b) :
    Tendsto (fun n => periodQuartic x (b * n) - periodQuartic x n) atTop
      (𝓝 (-(11 / (3 * Real.pi ^ 2)) * action x * Real.log b)) := by
  have ht := (radial_difference (W := response x) (fun z hz => smooth_response_on_band z x hz)
    (integrand (colors x) (defect (colors x))) (central_response x) hb).div_const ((2*Real.pi)^4)
  simp only [periodQuartic, ← sub_div]
  rw [← integrated_symbol x (defect (colors x)), div_mul_eq_mul_div]
  exact ht

theorem doubling :
    ∀ᶠ n in atTop, (periodQuartic (probe 1 1) (2 * n) -
      periodQuartic (probe 1 1) n) / 2 ∈ Set.Ioo (-0.2576 : ℝ) (-0.2575) := by
  have ht := (lattice_decrement (probe 1 1) (b := 2) (by decide)).div_const 2
  apply ht.eventually
  have he : -(11 / (3 * Real.pi ^ 2)) * action (probe 1 1) * Real.log (↑(2 : ℕ)) / 2 =
      -(4 * (2 : ℝ) ^ 2 * CouplingDrift.oneLoopCoefficient * Real.log 2) := by
    rw [action_probe, Nat.cast_ofNat, CouplingDrift.oneLoopCoefficient]
    ring
  obtain ⟨hl, hu⟩ := CouplingDrift.su2_blockStepDrift_bounds
  rw [he]
  exact Ioo_mem_nhds (neg_lt_neg hu) (neg_lt_neg hl)

end Mettapedia.QuantumTheory.YangMills.WilsonPeriodDrift.Fourier
