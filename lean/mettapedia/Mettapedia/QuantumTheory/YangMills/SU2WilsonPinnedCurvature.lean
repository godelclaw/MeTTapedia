import Mettapedia.ProbabilityTheory.LogConcave
import Mettapedia.Analysis.SquaredResidual
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSmallFieldHessian
import Mettapedia.QuantumTheory.YangMills.SU2HaarLaplace

/-!
# Curvature of a lower density for observed Wilson links

Use a logarithmic ball about each recorded direction. Replace the ordered
plaquette cost by a larger cost which agrees at all chords up to the
square of the chart radius. This permits an exact positive splitting
of the density. The Hessian loss in the modified part is quadratic in
the radius, uniformly in the four recorded directions.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
noncomputable section
open Finset
open scoped Quaternion InnerProductSpace ContDiff Topology

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonPinnedCurvature
open Mettapedia.Analysis.SquaredResidual
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonAveragedNormalizerHessian SU2WilsonAveragedSmallFieldHessian
open SU2WilsonAveragedHessian SU2WilsonAveragedLinearization
open SU2HaarLaplace StrongCouplingCrossing

local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q := by simpa only [star_trivial] using Quaternion.star_smul r q

abbrev Patch := Fin 4 → Vector

def loop (O : Fin 4 → SU2) (B : Patch) : SU2 :=
  holonomy (fun i => expChart (B i) * O i)

def face (d : ℝ) (O : Fin 4 → SU2) (B : Patch) : ℝ :=
  cost d (coordinateMass B) (‖quaternion (loop O B)-1‖^2)

theorem face_ge {d : ℝ} (hd : 0 < d) (O : Fin 4 → SU2) (B : Patch) :
    potential (loop O B) ≤ face d O B := by
  refine le_trans ?_ (cost_ge hd (m:=coordinateMass B)
    (sum_nonneg fun _ _ => sq_nonneg _) _)
  rw [norm_quaternion_sub_one_sq]
  linarith

theorem face_eq {d : ℝ} (O : Fin 4 → SU2) (B : Patch)
    (h : ‖quaternion (loop O B)-1‖ ≤ d^2) :
    face d O B = potential (loop O B) := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [←pow_mul] at hh
  rw [face,cost_eq _ hh,norm_quaternion_sub_one_sq]
  ring

theorem split {d β : ℝ} (hd : 0 < d) (hβ : 0 ≤ β) (O : Fin 4 → SU2) (B : Patch) :
    let a := Real.exp (-β * (face d O B - potential (loop O B)))
    0 < a ∧ a ≤ 1 ∧ Real.exp (-β * potential (loop O B)) * a =
      Real.exp (-β * face d O B) := by
  dsimp only
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr (face_ge hd O B))),?_⟩
  rw [←Real.exp_add]
  congr 1
  ring

private lemma mass_le {d : ℝ} {B : Patch} (hB : ∀ i, ‖B i‖ ≤ 2*d) :
    coordinateMass B ≤ 16*d^2 := by
  refine (sum_le_sum (s:=univ) (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hB i) 2)).trans ?_
  simp
  linarith

private lemma mass_deriv (B A : Patch) (s : ℝ) :
    HasDerivAt (fun t : ℝ => coordinateMass (B+t • A))
      (∑ i, 2 * ⟪B i+s • A i,A i⟫_ℝ) s := by
  refine HasDerivAt.fun_sum (A:=fun i (t : ℝ) => ‖B i+t • A i‖^2) ?_
  intro i _
  apply HasDerivAt.norm_sq
  simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (A i)).const_add (B i)

private lemma mass_second (B A : Patch) :
    HasDerivAt (deriv (fun t : ℝ => coordinateMass (B+t • A)))
      (2 * coordinateMass A) 0 := by
  rw [funext fun s => (mass_deriv B A s).deriv,coordinateMass,mul_sum]
  refine HasDerivAt.fun_sum (A:=fun i (t : ℝ) => 2 * ⟪B i+t • A i,A i⟫_ℝ) ?_
  intro i _
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (‖A i‖^2)).const_add
    ⟪B i,A i⟫_ℝ).const_mul 2

private lemma length_le (A : Patch) :
    ∑ i, ‖A i‖ ≤ 2*√(coordinateMass A) := by
  have h : 0 ≤ coordinateMass A := sum_nonneg (fun _ _ => sq_nonneg _)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt h]
  simpa [coordinateMass,show (2:ℝ)^2=4 by norm_num] using sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun i => ‖A i‖)

private lemma mass_first {d : ℝ} (hd : 0 < d) {B : Patch}
    (hB : ∀ i, ‖B i‖ ≤ 2*d) (A : Patch) :
    |deriv (fun t : ℝ => coordinateMass (B+t • A)) 0| ≤ 8*d*√(coordinateMass A) := by
  rw [(mass_deriv B A 0).deriv]
  simp only [zero_smul,add_zero]
  calc
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, 4*d*‖A i‖ := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith only [abs_real_inner_le_norm (B i) (A i),
        mul_le_mul_of_nonneg_right (hB i) (norm_nonneg (A i))]
    _ ≤ _ := by
      rw [←mul_sum]
      linarith only [mul_le_mul_of_nonneg_left (length_le A) hd.le]

lemma loop_jet (O : Fin 4 → SU2) (B A : Patch) (hB : ∀ i, ‖B i‖ ≤ 1) :
    UnitCurveJet (fun t => quaternion (loop O (B + t • A))) 0 (3*∑ i, ‖A i‖) := by
  have H i := (unitCurveJet_logRay (hB i) (A i)).mul (UnitCurveJet.const (O i) 0)
  have he := (((H 0).mul (H 1)).mul (H 2).conjugate).mul (H 3).conjugate
  simpa only [loop,holonomy,quaternion_mul,quaternion_inv_star,Pi.add_apply,Pi.smul_apply,
    add_zero,Fin.sum_univ_four,mul_add,add_assoc] using he

theorem face_smooth {d : ℝ} (hd : 0 < d) (O : Fin 4 → SU2) :
    ContDiff ℝ 2 (face d O) := by
  have h (i : Fin 4) : ContDiff ℝ 2 (fun B : Patch => quaternion (expChart (B i))*
      quaternion (O i)) :=
    ((contDiff_quaternion_expChart.of_le (by simp : (2:ℕ∞ω) ≤ ω)).comp
      (contDiff_apply ℝ (fun _ => SU2WilsonCoordinates.Vector) i)).mul contDiff_const
  have hs : ContDiff ℝ 2 (fun B : Patch => quaternion (loop O B)-1) := by
    simp only [loop,holonomy,quaternion_mul,quaternion_inv_star]
    exact ((((h 0).mul (h 1)).mul ((starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (h 2))).mul ((starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (h 3))).sub contDiff_const
  have hx : ContDiff ℝ 2 (fun B : Patch => ‖quaternion (loop O B)-1‖^2) :=
    (contDiff_norm_sq ℝ).comp hs
  have hm : ContDiff ℝ 2 (fun B : Patch => coordinateMass B) := by
    unfold coordinateMass
    exact ContDiff.sum (fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ (fun _ => SU2WilsonCoordinates.Vector) i))
  exact (hx.div_const 2).add
    ((hm.mul ((ramp_smooth (pow_pos hd 4)).comp hx)).div_const _)

/-- Bound in the counting mass with no restriction on the background. -/
theorem face_hessian {d : ℝ} (hd : 0 < d) (hd1 : 2*d ≤ 1)
    (O : Fin 4 → SU2) (B A : Patch) (hB : ∀ i, ‖B i‖ ≤ 2*d) :
    -(2^26)*d^2*coordinateMass A ≤ fderiv ℝ (fderiv ℝ (face d O)) B A A ∧
    fderiv ℝ (fderiv ℝ (face d O)) B A A ≤ 2^10*coordinateMass A/d^2 := by
  have h0 (V : Patch) : 0 ≤ coordinateMass V := sum_nonneg (fun _ _ => sq_nonneg _)
  let m := fun t : ℝ => coordinateMass (B+t • A)
  let f := fun t : ℝ => quaternion (loop O (B+t • A))
  have h := loop_jet O B A (fun i => (hB i).trans hd1)
  have hs : ‖deriv f 0‖ ≤ 6*√(coordinateMass A) :=
    h.speed.trans (by linarith only [length_le A])
  have ha : ‖deriv (deriv f) 0‖ ≤ 36*√(coordinateMass A)^2 := by
    apply h.acceleration.trans
    have hu : 3*∑ i, ‖A i‖ ≤ 6*√(coordinateMass A) := by linarith only [length_le A]
    linarith only [pow_le_pow_left₀ (by positivity) hu 2]
  have h0m : m 0 = coordinateMass B := by simp [m]
  have he := curve_bounds m (fun t => f t - 1) hd (by linarith)
    (Real.sqrt_nonneg (coordinateMass A)) (fun s => (mass_deriv B A s).differentiableAt)
    (by rw [h0m]; exact h0 B) (h0m.le.trans (mass_le hB)) (mass_first hd hB A)
    (by rw [Real.sq_sqrt (h0 A)]; exact mass_second B A) (h.smooth.sub contDiff_const)
    ((norm_sub_le _ _).trans (by norm_num [f,norm_quaternion]))
    (by simpa using hs) (by rw [show deriv (fun s => f s - 1) = deriv f from funext (fun _ => deriv_sub_const _)]; exact ha)
  rw [←deriv2_ray_at (face_smooth hd O).contDiffAt A]
  simpa only [Real.sq_sqrt (h0 A),face,m,f] using he

/-- The prescribed observation in its own frame, up to a constant
independent of the log coordinate. The Haar Jacobian stays in the cost. -/
def site (b : ℝ) (x : Vector) : ℝ := b * potential (expChart x) + haarPotential x

lemma site_smooth (b : ℝ) {x : Vector} (hx : ‖x‖ < Real.pi) :
    ContDiffAt ℝ 2 (site b) x := by
  have h : ContDiff ℝ 2 (fun v => potential (expChart v)) := by
    simp_rw [Thermal.potential_eq,scalar_eq_quaternion_re]
    exact contDiff_const.sub (realCLM.contDiff.comp
      (contDiff_quaternion_expChart.of_le (by simp)))
  exact (contDiffAt_const.mul h.contDiffAt).add ((contDiffAt_haarPotential hx).of_le (by simp))

lemma site_ray {u b : ℝ} (hu : 1024*Real.exp 2 ≤ u) (hb : b ∈ Set.Icc (u/2) (2*u))
    {x : Vector} (hx : ‖x‖ ≤ 1/108) (v : Vector) :
    let a := deriv (deriv (fun t : ℝ => site b (x+t • v))) 0
    u/4 * ‖v‖^2 ≤ a ∧ a ≤ 3*u * ‖v‖^2 := by
  have hx1 : ‖x‖ ≤ 1 := by linarith
  have h := relativeUnitCurveJet_logRay hx1 v
  have hr := relative_potential_second (f:=fun t => expChart (x+t • v))
    (g:=fun t => expChart (t • v)) h
  have h0 := (potential_hessian _ h.right.smooth (by simp)).deriv
  rw [(hasDerivAt_expChart v).deriv,norm_imaginary] at h0
  rw [h0] at hr
  have hc : ContDiffAt ℝ 2 (fun t : ℝ => b*potential (expChart (x+t • v))) 0 :=
    contDiffAt_const.mul (contDiff_potential _ h.left.smooth).contDiffAt
  have hh := abs_le.mp (haarPotential_ray_second_bound hx1 v)
  dsimp only [site]
  rw [deriv_deriv_add_of_contDiffAt hc (haarPotential_ray_regular hx1 v),
    deriv2_const_mul b (fun t => potential (expChart (x+t • v)))]
  have hu0 : 0 ≤ u := le_trans (by positivity) hu
  have hb0 : 0 ≤ b := le_trans (by positivity) hb.1
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hr).1 hb0
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hr).2 hb0
  have h3 := mul_le_mul_of_nonneg_left hx (mul_nonneg hb0 (sq_nonneg ‖v‖))
  have h4 := mul_le_mul_of_nonneg_right hu (sq_nonneg ‖v‖)
  have h5 := mul_le_mul_of_nonneg_right hb.1 (sq_nonneg ‖v‖)
  have h6 := mul_le_mul_of_nonneg_right hb.2 (sq_nonneg ‖v‖)
  constructor <;> linarith only [h1,h2,h3,h4,h5,h6,hh.1,hh.2]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Every face reads four links in Wilson order. The mass inequality
expresses the incidence bound, with multiplicity. -/
structure Region (ι κ : Type*) [Fintype ι] [Fintype κ] where
  read : κ → Fin 4 → ι
  incidence (A : ι → Vector) :
    ∑ p, coordinateMass (A ∘ read p) ≤ 6 * coordinateMass A

namespace Region

variable (R : Region ι κ) (O : ι → SU2) (b : ι → ℝ)

def energy (β d : ℝ) (B : ι → Vector) : ℝ :=
  (∑ i, site (b i) (B i)) + β * ∑ p, face d (O ∘ R.read p) (B ∘ R.read p)

lemma smooth (β : ℝ) {d : ℝ} (hd : 0 < d) {B : ι → Vector} (hB : ‖B‖ < 1) :
    ContDiffAt ℝ 2 (R.energy O b β d) B := by
  apply ContDiffAt.add
  · apply ContDiffAt.sum
    intro i _
    exact (site_smooth (b i) ((norm_le_pi_norm B i).trans_lt
      (hB.trans (by linarith [Real.two_le_pi])))).comp (f := fun X : ι → Vector => X i) B (contDiff_apply ℝ (fun _ => SU2WilsonCoordinates.Vector) i).contDiffAt
  · apply ContDiffAt.mul contDiffAt_const
    apply ContDiffAt.sum
    intro p _
    apply (face_smooth hd _).contDiffAt.comp B
    exact (contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ => SU2WilsonCoordinates.Vector) (R.read p i)).contDiffAt

lemma faces_ray {d : ℝ} (hd : 0 < d) (hd1 : 2*d ≤ 1) (B A : ι → Vector)
    (hB : ‖B‖ ≤ 2*d) :
    let a := deriv (deriv (fun t : ℝ =>
      ∑ p, face d (O ∘ R.read p) ((B+t • A) ∘ R.read p))) 0;
    -(2^26)*d^2*(6*coordinateMass A) ≤ a ∧ a ≤ (2^10/d^2)*(6*coordinateMass A) := by
  let f (p : κ) (t : ℝ) := face d (O ∘ R.read p) ((B + t • A) ∘ R.read p)
  have hc p : ContDiffAt ℝ 2 (f p) 0 :=
    (face_smooth hd _).contDiffAt.comp 0 (show ContDiffAt ℝ 2
      (fun t : ℝ => (B+t • A) ∘ R.read p) 0 from
      (contDiff_pi.mpr fun i => (show ContDiff ℝ 2
        (fun t : ℝ => B (R.read p i)+t • A (R.read p i)) by fun_prop)).contDiffAt)
  have he (p : κ) : deriv (deriv (f p)) 0 =
      fderiv ℝ (fderiv ℝ (face d (O ∘ R.read p))) (B ∘ R.read p) (A ∘ R.read p) (A ∘ R.read p) :=
    deriv2_ray_at (face_smooth hd _).contDiffAt _
  have hx p := face_hessian hd hd1 (O ∘ R.read p) (B ∘ R.read p)
    (A ∘ R.read p) (fun i => (norm_le_pi_norm B _).trans hB)
  dsimp only
  rw [deriv2_sum f hc]
  simp_rw [he]
  constructor
  · have hl := mul_le_mul_of_nonpos_left (R.incidence A)
      (show -(2:ℝ)^26*d^2 ≤ 0 by exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg d))
    rw [mul_sum] at hl
    exact hl.trans (sum_le_sum fun p _ => (hx p).1)
  · have hu := mul_le_mul_of_nonneg_left (R.incidence A) (show (0:ℝ) ≤ 2^10/d^2 by positivity)
    rw [mul_sum] at hu
    exact (sum_le_sum fun p _ => (hx p).2.trans_eq (by ring)).trans hu

/-- Uniform Hessian interval on the doubled ball. It includes all free
variations at fixed values of any subset of the links in the chart. -/
theorem hessian {d u β : ℝ} (hd : 0 < d) (hu : 1024*Real.exp 2 ≤ u)
    (hβ : u ≤ β) (hscale : 2^32*β*d^2 ≤ u) (hb : ∀ i, b i ∈ Set.Icc (u/2) (2*u))
    (B A : ι → Vector) (hB : ‖B‖ ≤ 2*d) :
    let H := fderiv ℝ (fderiv ℝ (R.energy O b β d)) B A A
    u/8 * coordinateMass A ≤ H ∧ H ≤ (8192*β/d^2) * coordinateMass A := by
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hβ0 := hu0.trans_le hβ
  have hd1 : 2*d ≤ 1/108 := by
    by_contra! h
    have ha : 1 < 2^32*d^2 := by nlinarith
    linarith only [mul_lt_mul_of_pos_right ha hβ0,hscale,hβ]
  have hx i := (norm_le_pi_norm B i).trans (hB.trans hd1)
  let f (i : ι) (t : ℝ) := site (b i) (B i+t • A i)
  let g (t : ℝ) := ∑ p, face d (O ∘ R.read p) ((B+t • A) ∘ R.read p)
  have hf i : ContDiffAt ℝ 2 (f i) 0 := by
    have hsmall : ‖B i+(0:ℝ) • A i‖ < Real.pi := by
      simpa using (hx i).trans_lt (by linarith [Real.two_le_pi] : (1:ℝ)/108 < Real.pi)
    exact (site_smooth (b i) hsmall).comp (f := fun t : ℝ => B i+t • A i) 0
      (show ContDiffAt ℝ 2 (fun t : ℝ => B i+t • A i) 0 by fun_prop)
  have hg : ContDiffAt ℝ 2 g 0 := by
    apply ContDiffAt.sum
    intro p _
    apply (face_smooth hd _).contDiffAt.comp 0
    exact (contDiff_pi.mpr fun i => (show ContDiff ℝ 2
      (fun t : ℝ => B (R.read p i)+t • A (R.read p i)) by fun_prop)).contDiffAt
  have hl : u/4 * coordinateMass A ≤ ∑ i, deriv (deriv (f i)) 0 := by
    rw [coordinateMass,mul_sum]
    exact sum_le_sum fun i _ => (site_ray hu (hb i) (hx i) (A i)).1
  have hr : ∑ i, deriv (deriv (f i)) 0 ≤ 3*u * coordinateMass A := by
    rw [coordinateMass,mul_sum]
    exact sum_le_sum fun i _ => (site_ray hu (hb i) (hx i) (A i)).2
  have hface := R.faces_ray O hd (by linarith) B A hB
  have hM : 0 ≤ coordinateMass A := sum_nonneg (fun _ _ => sq_nonneg _)
  have hlow : u/8 * coordinateMass A ≤ u/4 * coordinateMass A +
      β * (-(2^26)*d^2*(6*coordinateMass A)) := by
    linarith only [mul_le_mul_of_nonneg_right hscale hM,mul_nonneg hu0.le hM]
  have hhigh : 3*u * coordinateMass A + β*((2^10/d^2)*(6*coordinateMass A))
      ≤ (8192*β/d^2)*coordinateMass A := by
    have h1 : u*d^2 ≤ β := (mul_le_of_le_one_right hu0.le
      (pow_le_one₀ hd.le (by linarith) : d^2 ≤ 1)).trans hβ
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h1 hM,mul_nonneg hβ0.le hM]
  dsimp only
  rw [←deriv2_ray_at (R.smooth O b β hd (hB.trans_lt (by linarith))) A]
  change u/8 * coordinateMass A ≤ deriv (deriv (fun t => (∑ i, f i t) + β*g t)) 0 ∧
    deriv (deriv (fun t => (∑ i, f i t) + β*g t)) 0 ≤ _
  rw [deriv_deriv_add_of_contDiffAt (ContDiffAt.sum (fun i _ => hf i)) (contDiffAt_const.mul hg),
    deriv2_sum f hf,deriv2_const_mul]
  exact ⟨hlow.trans (add_le_add hl (mul_le_mul_of_nonneg_left hface.1 hβ0.le)),
    (add_le_add hr (mul_le_mul_of_nonneg_left hface.2 hβ0.le)).trans hhigh⟩

open MeasureTheory _root_.ProbabilityTheory Mettapedia.ProbabilityTheory.LogConcave
open scoped Classical

/-- On the regular part of the labeled law each free field has this
distribution, for the observed directions and a fixed exterior in the chart. -/
def law (β d : ℝ) (s : Finset ι) (V : ι → Vector) : Measure (s → Vector) :=
  (volume.restrict (Metric.ball 0 d)).tilted
    (fun x => -R.energy O b β d (freezeCoordinates s V x))

/-- The two blocks may be the even and odd distance layers, independently
of the number of layers and of the shape of the frozen region. -/
theorem two_blocks {d u β : ℝ} (hd : 0 < d) (hu : 1024*Real.exp 2 ≤ u)
    (hβ : u ≤ β) (hscale : 2^32*β*d^2 ≤ u) (hb : ∀ i, b i ∈ Set.Icc (u/2) (2*u))
    (s : Finset ι) (V : ι → Vector) (hV : ∀ i ∉ s, ‖V i‖ ≤ 2*d)
    (parity : s → Bool) (F : (s → Vector) → ℝ)
    (hF : MemLp F 2 (R.law O b β d s V)) :
    let μ := R.law O b β d s V
    variance F μ ≤ (3+2*(8192*β/d^2)/(u/8)) * ∑ a : Bool, variance
      (F - μ[F | MeasurableSpace.comap
        (fun y (i : {i // i ∉ univ.filter (fun i : s => parity i = a)}) => y i)
        inferInstance]) μ := by
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hβ0 := hu0.trans_le hβ
  have hd1 : 2*d < 1 := by
    by_contra! h
    have ha : 1 < 2^32*d^2 := by nlinarith
    linarith only [mul_lt_mul_of_pos_right ha hβ0,hscale,hβ]
  simpa only [pow_one,law] using euclideanBlock_fiber_variance_colours_le hd hd1
    (R.energy O b β d) (fun _ hx => R.smooth O b β hd hx)
    (show 0 < u/8 by positivity) (show 0 ≤ 8192*β/d^2 by positivity)
    (fun B hB A => (R.hessian O b hd hu hβ hscale hb B A hB).1)
    (fun B hB A => (R.hessian O b hd hu hβ hscale hb B A hB).2)
    s V hV 1 (by simp) parity F hF

end Region
end Mettapedia.QuantumTheory.YangMills.SU2WilsonPinnedCurvature
