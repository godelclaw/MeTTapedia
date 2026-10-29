import Mettapedia.QuantumTheory.YangMills.WilsonKernelCompletion
import Mathlib.Analysis.Calculus.LocalExtr.Basic
/-!
# The exact Haar factor in a regular Gaussian completion

The Pauli-normalized one-link Haar density is the existing `haarJacobian`.
Subtracting its value at the origin from its negative logarithm removes
only an explicit vacuum constant. Its first jet at the origin is zero,
and the existing second-response bound gives Lipschitz coefficient
`64 * exp 2 * r` on the coordinate ball of radius `0 <= r <= 1`.

A radial clipping gives a bounded, nonnegative, continuous completion of
this one-link cost on the whole Lie algebra. It preserves locality and
all isometric rotation frames, including outside its agreement ball.
The exact product Jacobian equals its value at zero times the exponential
of the negative completed cost on that ball.

Adding this factor to the bounded completion of the actual kernel residual
retains a finite-row source comparison under the explicitly normalized
auxiliary Gaussian law. General source means keep their Gaussian minimum,
determinant and displacement. The local-factor construction in `WilsonKernelCompletion` also supplies
a concrete kernel-plus-Haar completion: its physical kernel factors are
gauge invariant and retain their ordered-path supports. The local response
parameter is at most `(471104225280 * abs p ^ 3 + 64 * exp 2 * abs p) / beta`
in the thermal window. Its outside-chart values remain auxiliary.

The comparison constants precede volume,
retained fields, root centers, frames and Gaussian depth; the completion
is chosen before the source.

At thermal root radius `abs p / sqrt beta`, the Haar contribution to the
response parameter is at most `64 * exp 2 * abs p / beta`. Together with
the kernel contribution it becomes uniformly small in the stated current
coupling window. This is not preservation of the full generated Haar law:
the nonlinear block-constraint Taylor remainder, generated prior, matched
flat kinetic data and source-weighted regional reconstruction are absent
from this auxiliary comparison.
-/

noncomputable section
open Finset Set Filter
open scoped Classical Quaternion Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Mettapedia.QuantumTheory.YangMills.WilsonHaarCompletion
open SU2WilsonCoordinates SU2HaarLaplace
open WilsonKernelCompletion

lemma haarPotential_zero_le {a : Vector} (ha : ‖a‖<Real.pi) : haarPotential 0≤haarPotential a := by
  have hl:=Real.log_le_log (haarJacobian_pos ha) (haarJacobian_le_center a)
  simpa only [haarPotential] using neg_le_neg hl

/-- The exact Haar volume has no linear contact at the chart center. -/
lemma haarPotential_first_zero : fderiv ℝ haarPotential (0:Vector)=0 := by
  have hmin : IsLocalMin haarPotential (0:Vector):=by
    have hh : ∀ᶠa : Vector in 𝓝 0,‖a‖<Real.pi:=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using Real.pi_pos)
    exact hh.mono (fun _ ha=>haarPotential_zero_le ha)
  exact hmin.fderiv_eq_zero

lemma haarPotential_first_le {a : Vector} (ha : ‖a‖≤1) :
    ‖fderiv ℝ haarPotential a‖≤(64*Real.exp 2)*‖a‖ := by
  have hd (x : Vector) (hx : x∈Metric.closedBall (0:Vector) ‖a‖) :
      DifferentiableAt ℝ (fderiv ℝ haarPotential) x := by
    have hx1 : ‖x‖≤1:=(show ‖x‖≤‖a‖ by simpa only [Metric.mem_closedBall,dist_zero_right] using hx).trans ha
    exact ((contDiffAt_haarPotential (hx1.trans_lt (by linarith [Real.two_le_pi]))).fderiv_right
      (by simp : (1:ℕ∞ω)+1≤ω)).differentiableAt (by simp)
  have hb (x : Vector) (hx : x∈Metric.closedBall (0:Vector) ‖a‖) :
      ‖fderiv ℝ (fderiv ℝ haarPotential) x‖≤64*Real.exp 2 := by
    have he : ‖fderiv ℝ (fderiv ℝ haarPotential) x‖=‖iteratedFDeriv ℝ 2 haarPotential x‖:=by
      rw [←norm_iteratedFDeriv_one (fderiv ℝ haarPotential),norm_iteratedFDeriv_fderiv]
    rw [he]
    exact norm_haarPotential_hessian_le ((show ‖x‖≤‖a‖ by simpa only [Metric.mem_closedBall,dist_zero_right] using hx).trans ha)
  have hh:=Convex.norm_image_sub_le_of_norm_fderiv_le hd hb
    (convex_closedBall (0:Vector) ‖a‖) (by simp : (0:Vector)∈Metric.closedBall 0 ‖a‖)
    (by simp : a∈Metric.closedBall (0:Vector) ‖a‖)
  simpa only [haarPotential_first_zero,sub_zero] using hh

def residual (a : Vector) : ℝ:=haarPotential a-haarPotential 0

lemma residual_pairwise {r : ℝ} (hr : r≤1) {a b : Vector} (ha : ‖a‖≤r) (hb : ‖b‖≤r) :
    |residual a-residual b|≤(64*Real.exp 2*r)*‖a-b‖ := by
  have hd (x : Vector) (hx : x∈Metric.closedBall (0:Vector) r) : DifferentiableAt ℝ haarPotential x:=by
    have hx1 : ‖x‖≤1:=(show ‖x‖≤r by simpa only [Metric.mem_closedBall,dist_zero_right] using hx).trans hr
    exact (contDiffAt_haarPotential (hx1.trans_lt (by linarith [Real.two_le_pi]))).differentiableAt (by simp)
  have hbound (x : Vector) (hx : x∈Metric.closedBall (0:Vector) r) :
      ‖fderiv ℝ haarPotential x‖≤64*Real.exp 2*r:=by
    have hxr : ‖x‖≤r:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
    exact (haarPotential_first_le (hxr.trans hr)).trans (mul_le_mul_of_nonneg_left hxr (by positivity))
  have hh:=Convex.norm_image_sub_le_of_norm_fderiv_le hd hbound (convex_closedBall (0:Vector) r)
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using hb)
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using ha)
  simpa only [Real.norm_eq_abs,residual,sub_sub_sub_cancel_right] using hh

lemma residual_bound {r : ℝ} (hr0 : 0≤r) (hr : r≤1) {a : Vector} (ha : ‖a‖≤r) :
    |residual a|≤64*Real.exp 2*r^2 := by
  have hh:=residual_pairwise hr ha (show ‖(0:Vector)‖≤r by simpa using hr0)
  simp only [residual,sub_self,sub_zero] at hh
  apply hh.trans
  change (64*Real.exp 2*r)*‖a‖≤_
  calc
    _≤(64*Real.exp 2*r)*r:=mul_le_mul_of_nonneg_left ha (by positivity)
    _= _ :=by ring

private def axis : Vector:=PiLp.single 2 (0:Fin 3) 1
private lemma norm_axis : ‖axis‖=1:=by simp [axis]

def clippedVector (r : ℝ) (a : Vector) : Vector:=min r ‖a‖ • axis

lemma clippedVector_norm {r : ℝ} (hr : 0≤r) (a : Vector) : ‖clippedVector r a‖=min r ‖a‖ := by
  rw [clippedVector,norm_smul,norm_axis,mul_one,Real.norm_eq_abs,abs_of_nonneg (le_min hr (norm_nonneg _))]

lemma clippedVector_lipschitz (r : ℝ) (a b : Vector) : ‖clippedVector r a-clippedVector r b‖≤‖a-b‖ := by
  have hn : LipschitzWith 1 (fun a : Vector=>‖a‖):=by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm,Real.norm_eq_abs] using abs_norm_sub_norm_le a b
  have hh:=(hn.const_min r).dist_le_mul a b
  rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm] at hh
  rw [clippedVector,clippedVector,←sub_smul,norm_smul,norm_axis,mul_one,Real.norm_eq_abs]
  simpa only [min_comm] using hh

def linkCompletion (r : ℝ) (a : Vector) : ℝ:=residual (clippedVector r a)

lemma linkCompletion_agrees {r : ℝ} (hr0 : 0≤r) {a : Vector} (ha : ‖a‖≤r) :
    linkCompletion r a=residual a := by
  have he : ‖clippedVector r a‖=‖a‖:=by rw [clippedVector_norm hr0,min_eq_right ha]
  simp only [linkCompletion,residual,haarPotential,haarJacobian,he]

lemma linkCompletion_bound {r : ℝ} (hr0 : 0≤r) (hr : r≤1) (a : Vector) :
    |linkCompletion r a|≤64*Real.exp 2*r^2 := by
  exact residual_bound hr0 hr ((clippedVector_norm hr0 a).trans_le (min_le_left _ _))

lemma linkCompletion_lipschitz {r : ℝ} (hr0 : 0≤r) (hr : r≤1) (a b : Vector) :
    |linkCompletion r a-linkCompletion r b|≤64*Real.exp 2*r*‖a-b‖ := by
  have hca : ‖clippedVector r a‖≤r:=(clippedVector_norm hr0 a).trans_le (min_le_left _ _)
  have hcb : ‖clippedVector r b‖≤r:=(clippedVector_norm hr0 b).trans_le (min_le_left _ _)
  exact (residual_pairwise hr hca hcb).trans (mul_le_mul_of_nonneg_left (clippedVector_lipschitz r a b) (by positivity))

lemma continuous_linkCompletion {r : ℝ} (hr0 : 0≤r) (hr : r≤1) : Continuous (linkCompletion r) := by
  have hh : LipschitzWith (Real.toNNReal (64*Real.exp 2*r)) (linkCompletion r):=by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Real.dist_eq,Real.toNNReal_of_nonneg (by positivity),dist_eq_norm]
    exact linkCompletion_lipschitz hr0 hr a b
  exact hh.continuous

lemma linkCompletion_rotation {r : ℝ} (O : Vector ≃ₗᵢ[ℝ] Vector) (a : Vector) :
    linkCompletion r (O a)=linkCompletion r a := by
  simp only [linkCompletion,clippedVector,LinearIsometryEquiv.norm_map]

lemma linkCompletion_nonneg {r : ℝ} (hr0 : 0≤r) (hr : r≤1) (a : Vector) :
    0≤linkCompletion r a := by
  have hh : ‖clippedVector r a‖≤1:=(clippedVector_norm hr0 a).trans_le ((min_le_left _ _).trans hr)
  exact sub_nonneg.mpr (haarPotential_zero_le (hh.trans_lt (by linarith [Real.two_le_pi])))

lemma linkCompletion_exp {r : ℝ} (hr0 : 0≤r) (hr : r≤1) {a : Vector} (ha : ‖a‖≤r) :
    Real.exp (-linkCompletion r a)=haarJacobian a/haarJacobian 0 := by
  rw [linkCompletion_agrees hr0 ha]
  have hpi : ‖a‖<Real.pi:=ha.trans_lt (hr.trans_lt (by linarith [Real.two_le_pi]))
  have h0 : ‖(0:Vector)‖<Real.pi:=by simpa using Real.pi_pos
  have he : -residual a=Real.log (haarJacobian a)-Real.log (haarJacobian 0):=by unfold residual haarPotential;ring
  rw [he,Real.exp_sub,Real.exp_log (haarJacobian_pos hpi),Real.exp_log (haarJacobian_pos h0)]

/-- The vacuum factor is explicit; the genuine Haar density is unchanged on the chart. -/
lemma productJacobian_completion {ι : Type*} [Fintype ι] {r : ℝ} (hr0 : 0≤r) (hr : r≤1)
    (A : ι→Vector) (hA : ∀i,‖A i‖≤r) :
    productJacobian A=productJacobian (0:ι→Vector)*Real.exp (-(∑i,linkCompletion r (A i))) := by
  classical
  rw [←sum_neg_distrib,Real.exp_sum]
  have he (i : ι) : haarJacobian (A i)=haarJacobian 0*Real.exp (-linkCompletion r (A i)):=by
    rw [linkCompletion_exp hr0 hr (hA i)]
    have h0 : haarJacobian (0:Vector)≠0:=(haarJacobian_pos (by simpa using Real.pi_pos)).ne'
    field_simp
  unfold productJacobian
  simp only [Pi.zero_apply,he,prod_mul_distrib]

open SU2WilsonAveragedRooted (RootIndex RootConfig)
open WilsonReferenceSourceComparison (Noise)

def rootedHaarCompletion (n : ℕ) (O : RootIndex n→Vector ≃ₗᵢ[ℝ] Vector) (r : ℝ)
    (x : Noise n→ℝ) : ℝ:=∑i : RootIndex n,linkCompletion r (framedRealTangent n O x i)

lemma continuous_rootedHaarCompletion {r : ℝ} (hr0 : 0≤r) (hr : r≤1)
    (n : ℕ) (O : RootIndex n→Vector ≃ₗᵢ[ℝ] Vector) : Continuous (rootedHaarCompletion n O r) := by
  unfold rootedHaarCompletion
  apply continuous_finsetSum
  intro i _
  exact (continuous_linkCompletion hr0 hr).comp ((continuous_apply i).comp (continuous_framedRealTangent n O))

lemma rootedHaarCompletion_bound {r : ℝ} (hr0 : 0≤r) (hr : r≤1)
    (n : ℕ) (O : RootIndex n→Vector ≃ₗᵢ[ℝ] Vector) (x : Noise n→ℝ) :
    |rootedHaarCompletion n O r x|≤(Fintype.card (RootIndex n):ℝ)*(64*Real.exp 2*r^2) := by
  unfold rootedHaarCompletion
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun i _=>linkCompletion_bound hr0 hr _)).trans
  simp only [sum_const,card_univ,nsmul_eq_mul]
  exact le_rfl

lemma rootedHaarCompletion_pairwise {r : ℝ} (hr0 : 0≤r) (hr : r≤1)
    (n : ℕ) (O : RootIndex n→Vector ≃ₗᵢ[ℝ] Vector) (x y : Noise n→ℝ) :
    |rootedHaarCompletion n O r x-rootedHaarCompletion n O r y|≤
      (64*Real.exp 2*r)*(∑i : Noise n,|x i-y i|) := by
  unfold rootedHaarCompletion
  rw [←sum_sub_distrib]
  calc
    _≤∑i : RootIndex n,|linkCompletion r (framedRealTangent n O x i)-linkCompletion r (framedRealTangent n O y i)|:=abs_sum_le_sum_abs _ _
    _≤∑i : RootIndex n,(64*Real.exp 2*r)*‖framedRealTangent n O x i-framedRealTangent n O y i‖:=
      sum_le_sum (fun i _=>linkCompletion_lipschitz hr0 hr _ _)
    _=(64*Real.exp 2*r)*(∑i : RootIndex n,‖framedRealTangent n O x i-framedRealTangent n O y i‖):=(mul_sum ..).symm
    _≤ _:=mul_le_mul_of_nonneg_left (framedRealTangent_l1 n O x y) (by positivity)

lemma rootedHaarCompletion_agrees {r : ℝ} (hr0 : 0≤r)
    (n : ℕ) (O : RootIndex n→Vector ≃ₗᵢ[ℝ] Vector) (x : Noise n→ℝ)
    (hx : ∀i,‖framedRealTangent n O x i‖≤r) :
    rootedHaarCompletion n O r x=∑i : RootIndex n,residual (framedRealTangent n O x i) := by
  unfold rootedHaarCompletion
  exact sum_congr rfl (fun i _=>linkCompletion_agrees hr0 (hx i))


lemma rootedHaarCompletion_factorization {r : ℝ} (hr0 : 0≤r) (hr : r≤1)
    (n : ℕ) (O : RootIndex n→Vector ≃ₗᵢ[ℝ] Vector) (x : Noise n→ℝ)
    (hx : ∀i,‖framedRealTangent n O x i‖≤r) :
    productJacobian (framedRealTangent n O x)=productJacobian (0:RootIndex n→Vector)*
      Real.exp (-rootedHaarCompletion n O r x) := by
  exact productJacobian_completion hr0 hr _ hx

open SU2WilsonBlockPilot SU2WilsonBlockIntegration StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAveragedBlock
open Mettapedia.ProbabilityTheory.GaussianQuadraticMoments
open Mettapedia.ProbabilityTheory.GaussianQuadraticSources
open Mettapedia.ProbabilityTheory.GaussianNonlinearSources
open MeasureTheory

def combinedEpsilon (s ε r β : ℝ) : ℝ:=
  (linkLipschitzBudget s ε*Real.exp r+64*Real.exp 2*r)/Real.sqrt β

lemma combinedEpsilon_eq (s ε r β : ℝ) :
    combinedEpsilon s ε r β=completionEpsilon s ε r β+64*Real.exp 2*r/Real.sqrt β:=by
  unfold combinedEpsilon completionEpsilon
  ring

/-- Kernel and Haar terms are combined before selecting the Gaussian source. -/
lemma exists_kernel_haar_gaussian_source {s ε β r : ℝ}
    (hs : 0≤s) (hε : 0≤ε) (hε1 : ε≤1/4096) (hβ : 0<β) (hr0 : 0≤r) (hr : r≤1)
    (n : ℕ) (V : Field n) (w : RootConfig n) (O : RootIndex n→Vector ≃ₗᵢ[ℝ] Vector) :
    ∃R : (Noise n→ℝ)→ℝ, Continuous R ∧
      (∀x,framedRealTangent n O x∈regularRootedChart n V w r ε→
        R x=totalRemainder s n (relativeRootedChart n V w (framedRealTangent n O x))+
          ∑i : RootIndex n,residual (framedRealTangent n O x i)) ∧
      (∀x,|R x|≤(Fintype.card (Link 4 n):ℝ)*((s/2+424)*(2048*ε)^2)+
        (Fintype.card (RootIndex n):ℝ)*(64*Real.exp 2*r^2)) ∧
      (∀j (T : Finset (Plaquette 4 (doubleIndex n))) t (m : Noise n→ℝ),0≤t→t<1→
        |Real.log (∫z,Real.exp (t*β*WilsonReferenceSourceComparison.sourceEnergy3 n j T m z)
          ∂(realLaw (β • WilsonReferenceSourceComparison.precision n j)).tilted (fun z=>-R z))-
          β*WilsonReferenceSourceComparison.sourceMinimumShift n j T t m-
          Real.log (WilsonReferenceSourceComparison.entropyRatio n j T β t)|≤
          (linkLipschitzBudget s ε*Real.exp r+64*Real.exp 2*r)*
            (∑i,|WilsonReferenceSourceComparison.sourceCenter n j T t m i|)+
          (9*(T.card:ℝ))*noisePrice (1-t)
            (Real.sqrt t*(combinedEpsilon s ε r β*WilsonReferenceSourceComparison.responseBudget))) ∧
      ∀j (T : Finset (Plaquette 4 (doubleIndex n))) t,0≤t→t<1→
        Real.log (∫z,Real.exp (t*β*WilsonReferenceSourceComparison.sourceEnergy3 n j T 0 z)
          ∂(realLaw (β • WilsonReferenceSourceComparison.precision n j)).tilted (fun z=>-R z))≤
          (9*(T.card:ℝ))*(-Real.log (1-t)/2+
            noisePrice (1-t) (Real.sqrt t*(combinedEpsilon s ε r β*WilsonReferenceSourceComparison.responseBudget))) := by
  obtain ⟨Rk,hRk,hek,hbk,hlk⟩:=exists_real_completion hs hε hε1 r n V w O
  let R : (Noise n→ℝ)→ℝ:=fun x=>Rk x+rootedHaarCompletion n O r x
  have hR : Continuous R:=hRk.add (continuous_rootedHaarCompletion hr0 hr n O)
  have hb : ∀x,|R x|≤(Fintype.card (Link 4 n):ℝ)*((s/2+424)*(2048*ε)^2)+
      (Fintype.card (RootIndex n):ℝ)*(64*Real.exp 2*r^2):=by
    intro x
    exact (abs_add_le _ _).trans (add_le_add (hbk x) (rootedHaarCompletion_bound hr0 hr n O x))
  have hL : 0≤linkLipschitzBudget s ε*Real.exp r+64*Real.exp 2*r:=
    add_nonneg (mul_nonneg (linkLipschitzBudget_nonneg hs ε) (Real.exp_nonneg _)) (by positivity)
  have hl (x y : Noise n→ℝ) : |R x-R y|≤
      (linkLipschitzBudget s ε*Real.exp r+64*Real.exp 2*r)*(∑i,|x i-y i|):=by
    have he : R x-R y=(Rk x-Rk y)+(rootedHaarCompletion n O r x-rootedHaarCompletion n O r y):=by dsimp [R];ring
    rw [he]
    apply (abs_add_le _ _).trans
    exact (add_le_add (hlk x y) (rootedHaarCompletion_pairwise hr0 hr n O x y)).trans_eq (by ring)
  have hE : 0≤combinedEpsilon s ε r β:=div_nonneg hL (Real.sqrt_nonneg _)
  have heq : combinedEpsilon s ε r β*Real.sqrt β=
      linkLipschitzBudget s ε*Real.exp r+64*Real.exp 2*r:=div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr hβ))
  refine ⟨R,hR,?_,hb,?_,?_⟩
  · intro x hx
    dsimp only [R]
    rw [hek x hx,rootedHaarCompletion_agrees hr0 n O x hx.1]
  · intro j T t m ht ht1
    have hh:=WilsonReferenceSourceComparison.completion_source_comparison n j T hβ ht ht1 hE m R hR.measurable hb
      (fun x y=>by rw [heq];exact hl x y)
    simpa only [heq] using hh
  · intro j T t ht ht1
    apply WilsonReferenceSourceComparison.zero_mean_completion_source_le n j T hβ ht ht1 hE R hR.measurable hb
    intro x y
    rw [heq]
    exact hl x y

lemma combinedEpsilon_thermal {β₀ β p : ℝ} (hβ₀ : 0≤β₀) (hβ : 1≤β) (hwindow : β₀≤2*β)
    (hr : |p|/Real.sqrt β≤1) : combinedEpsilon (4*β₀) (p^2/β) (|p|/Real.sqrt β) β≤
      ((7450694516736:ℝ)*Real.exp 1*|p|^3+(64*Real.exp 2)*|p|)/β := by
  have hβpos : 0<β:=by linarith only [hβ]
  have hsq:=Real.sq_sqrt hβpos.le
  rw [combinedEpsilon_eq]
  have hk:=completionEpsilon_thermal (p:=p) hβ₀ hβ hwindow (|p|/Real.sqrt β)
  have hh : 64*Real.exp 2*(|p|/Real.sqrt β)/Real.sqrt β=(64*Real.exp 2)*|p|/β:=by
    calc
      _=(64*Real.exp 2)*|p|/(Real.sqrt β*Real.sqrt β):=by ring
      _= _ :=by rw [←pow_two,hsq]
  rw [hh]
  apply (add_le_add hk le_rfl).trans
  have hc : (7450694516736:ℝ)*Real.exp (|p|/Real.sqrt β)*|p|^3/β≤
      (7450694516736:ℝ)*Real.exp 1*|p|^3/β:=by gcongr
  exact (add_le_add hc le_rfl).trans_eq (by ring)


/-- A common threshold is chosen before volume, backgrounds, frames and Gaussian depth. -/
lemma exists_thermal_combined_window {p₀ δ : ℝ} (hp₀ : 0≤p₀) (hδ : 0<δ) :
    ∃B : ℝ,2≤B ∧ ∀β₀, B≤β₀→∀β,β₀/2≤β→
      (p₀*(1+Real.log β₀)^2)^2/β≤1/4096 ∧
      |p₀*(1+Real.log β₀)^2|/Real.sqrt β≤1 ∧
      combinedEpsilon (4*β₀) ((p₀*(1+Real.log β₀)^2)^2/β)
        (|p₀*(1+Real.log β₀)^2|/Real.sqrt β) β≤δ := by
  obtain ⟨Bk,hBk,hk⟩:=exists_thermal_completion_window hp₀ (half_pos hδ) 1
  let C : ℝ:=64*Real.exp 2
  have hC : 0<C:=by dsimp [C];positivity
  refine ⟨max Bk (2*(2*C/δ)^2),hBk.trans (le_max_left _ _),?_⟩
  intro β₀ hβ₀ β hβ
  have hb0 : 2≤β₀:=(hBk.trans (le_max_left _ _)).trans hβ₀
  have hb0pos : 0≤β₀:=by linarith only [hb0]
  have hb1 : 1≤β:=by linarith only [hb0,hβ]
  have hbpos : 0<β:=by linarith only [hb1]
  have hh:=hk β₀ ((le_max_left _ _).trans hβ₀) β hβ
  let p:=p₀*(1+Real.log β₀)^2
  let r:=|p|/Real.sqrt β
  have hr0 : 0≤r:=div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hrsq : r^2=p^2/β:=by dsimp [r];rw [div_pow,sq_abs,Real.sq_sqrt hbpos.le]
  have hr : r≤1:=by nlinarith only [hh.1,hrsq,sq_nonneg (r-1)]
  have hb : (2*C/δ)^2≤β:=by
    have h0:=((le_max_right Bk (2*(2*C/δ)^2)).trans hβ₀)
    linarith only [h0,hβ]
  have hsqrt : 2*C/δ≤Real.sqrt β:=by
    have hs:=Real.sq_sqrt hbpos.le
    have ht : 0<2*C/δ:=by positivity
    nlinarith only [hs,hb,Real.sqrt_nonneg β,ht]
  have hj : C*r/Real.sqrt β≤δ/2:=by
    have hbound : C≤(δ/2)*Real.sqrt β:=by
      calc
        _=(δ/2)*(2*C/δ):=by field_simp
        _≤_:=mul_le_mul_of_nonneg_left hsqrt (by positivity)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr hC.le) (Real.sqrt_nonneg _)).trans
      ((div_le_iff₀ (Real.sqrt_pos.mpr hbpos)).mpr (by simpa only [mul_one] using hbound))
  have hkernel : completionEpsilon (4*β₀) (p^2/β) r β≤δ/2:=by
    apply le_trans _ hh.2
    unfold completionEpsilon
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr) (linkLipschitzBudget_nonneg (by positivity) _)
  refine ⟨hh.1,hr,?_⟩
  rw [combinedEpsilon_eq]
  exact (add_le_add hkernel hj).trans_eq (by ring)

open Finset Set MeasureTheory
open scoped Classical Topology
open SU2WilsonCoordinates SU2WilsonAveragedRooted StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAveragedBlock SU2WilsonBlockPilot
open WilsonKernelCompletion WilsonReferenceSourceComparison
open Mettapedia.ProbabilityTheory.GaussianQuadraticMoments
open Mettapedia.ProbabilityTheory.GaussianNonlinearSources

def localCombinedEpsilon (s ε r β : ℝ) : ℝ:=
  (130*pathLipschitzBudget s ε+64*Real.exp 2*r)/Real.sqrt β

def localKernelHaarCompletion (F : ∀n : ℕ,Link 4 n→C(Field (doubleIndex n),ℝ))
    (n : ℕ) (V : Field n) (w : RootConfig n) (O : RootIndex n→Vector ≃ₗᵢ[ℝ] Vector)
    (r : ℝ) (x : Noise n→ℝ) : ℝ:=realLocalCompletion F n V w O x+rootedHaarCompletion n O r x

private lemma localKernelHaarCompletion_data {s ε r : ℝ} (hs : 0≤s) (hr0 : 0≤r) (hr : r≤1)
    (F : ∀n : ℕ,Link 4 n→C(Field (doubleIndex n),ℝ))
    (hFb : ∀n l U,|F n l U|≤(s/2+424)*(2048*ε)^2)
    (hFl : ∀n l U V,|F n l U-F n l V|≤pathLipschitzBudget s ε*
      (∑b : SU2WilsonAveragedCurvature.PathIndex,‖quaternion (SU2WilsonAveragedPaths.path U l b)-
        quaternion (SU2WilsonAveragedPaths.path V l b)‖))
    (n : ℕ) (V : Field n) (w : RootConfig n) (O : RootIndex n→Vector ≃ₗᵢ[ℝ] Vector) :
    Continuous (localKernelHaarCompletion F n V w O r) ∧
      (∀x,|localKernelHaarCompletion F n V w O r x|≤
        (Fintype.card (Link 4 n):ℝ)*((s/2+424)*(2048*ε)^2)+
        (Fintype.card (RootIndex n):ℝ)*(64*Real.exp 2*r^2)) ∧
      ∀x y,|localKernelHaarCompletion F n V w O r x-localKernelHaarCompletion F n V w O r y|≤
        (130*pathLipschitzBudget s ε+64*Real.exp 2*r)*(∑i : Noise n,|x i-y i|) := by
  refine ⟨(continuous_realLocalCompletion F n V w O).add (continuous_rootedHaarCompletion hr0 hr n O),?_,?_⟩
  · intro x
    exact (abs_add_le _ _).trans (add_le_add (realLocalCompletion_bound F hFb n V w O x)
      (rootedHaarCompletion_bound hr0 hr n O x))
  · intro x y
    have he : localKernelHaarCompletion F n V w O r x-localKernelHaarCompletion F n V w O r y=
        (realLocalCompletion F n V w O x-realLocalCompletion F n V w O y)+
          (rootedHaarCompletion n O r x-rootedHaarCompletion n O r y):=by unfold localKernelHaarCompletion;ring
    rw [he]
    exact (abs_add_le _ _).trans ((add_le_add
      (totalLocalCompletion_rooted_pairwise (pathLipschitzBudget_nonneg hs ε) F hFl n V w O x y)
      (rootedHaarCompletion_pairwise hr0 hr n O x y)).trans_eq (by ring))

lemma local_kernel_haar_sources {s ε β r : ℝ} (hs : 0≤s) (hβ : 0<β) (hr0 : 0≤r) (hr : r≤1)
    (F : ∀n : ℕ,Link 4 n→C(Field (doubleIndex n),ℝ))
    (hFb : ∀n l U,|F n l U|≤(s/2+424)*(2048*ε)^2)
    (hFl : ∀n l U V,|F n l U-F n l V|≤pathLipschitzBudget s ε*
      (∑b : SU2WilsonAveragedCurvature.PathIndex,‖quaternion (SU2WilsonAveragedPaths.path U l b)-
        quaternion (SU2WilsonAveragedPaths.path V l b)‖))
    (n j : ℕ) (V : Field n) (w : RootConfig n) (O : RootIndex n→Vector ≃ₗᵢ[ℝ] Vector)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (ht : 0≤t) (ht1 : t<1) :
    (∀m : Noise n→ℝ,
      |Real.log (∫z,Real.exp (t*β*sourceEnergy3 n j T m z)
        ∂(realLaw (β • precision n j)).tilted (fun z=>-localKernelHaarCompletion F n V w O r z))-
        β*sourceMinimumShift n j T t m-Real.log (entropyRatio n j T β t)|≤
        (130*pathLipschitzBudget s ε+64*Real.exp 2*r)*(∑i,|sourceCenter n j T t m i|)+
        (9*(T.card:ℝ))*noisePrice (1-t) (Real.sqrt t*(localCombinedEpsilon s ε r β*responseBudget))) ∧
      Real.log (∫z,Real.exp (t*β*sourceEnergy3 n j T 0 z)
        ∂(realLaw (β • precision n j)).tilted (fun z=>-localKernelHaarCompletion F n V w O r z))≤
        (9*(T.card:ℝ))*(-Real.log (1-t)/2+
          noisePrice (1-t) (Real.sqrt t*(localCombinedEpsilon s ε r β*responseBudget))) := by
  obtain ⟨hc,hb,hl⟩:=localKernelHaarCompletion_data hs hr0 hr F hFb hFl n V w O
  have hL : 0≤130*pathLipschitzBudget s ε+64*Real.exp 2*r:=by
    exact add_nonneg (mul_nonneg (by norm_num) (pathLipschitzBudget_nonneg hs ε)) (by positivity)
  have hE : 0≤localCombinedEpsilon s ε r β:=div_nonneg hL (Real.sqrt_nonneg _)
  have heq : localCombinedEpsilon s ε r β*Real.sqrt β=130*pathLipschitzBudget s ε+64*Real.exp 2*r:=
    div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr hβ))
  constructor
  · intro m
    have hh:=completion_source_comparison n j T hβ ht ht1 hE m
      (localKernelHaarCompletion F n V w O r) hc.measurable hb
      (fun x y=>by rw [heq];exact hl x y)
    simpa only [heq] using hh
  · apply zero_mean_completion_source_le n j T hβ ht ht1 hE
      (localKernelHaarCompletion F n V w O r) hc.measurable hb
    intro x y
    rw [heq]
    exact hl x y

lemma localCombinedEpsilon_thermal {β₀ β p : ℝ} (hβ₀ : 0≤β₀) (hβ : 1≤β) (hwindow : β₀≤2*β) :
    localCombinedEpsilon (4*β₀) (p^2/β) (|p|/Real.sqrt β) β≤
      ((471104225280:ℝ)*|p|^3+(64*Real.exp 2)*|p|)/β := by
  have hβpos : 0<β:=by linarith only [hβ]
  have he : localCombinedEpsilon (4*β₀) (p^2/β) (|p|/Real.sqrt β) β=
      localEpsilon (4*β₀) (p^2/β) β+64*Real.exp 2*(|p|/Real.sqrt β)/Real.sqrt β:=by
    unfold localCombinedEpsilon localEpsilon;ring
  have hh : 64*Real.exp 2*(|p|/Real.sqrt β)/Real.sqrt β=(64*Real.exp 2)*|p|/β:=by
    calc
      _=(64*Real.exp 2)*|p|/(Real.sqrt β*Real.sqrt β):=by ring
      _= _ :=by rw [←pow_two,Real.sq_sqrt hβpos.le]
  rw [he,hh]
  exact (add_le_add (localEpsilon_thermal (p:=p) hβ₀ hβ hwindow) le_rfl).trans_eq (by ring)

lemma localCombinedEpsilon_le_combined {s r : ℝ} (hs : 0≤s) (hr0 : 0≤r) (ε β : ℝ) :
    localCombinedEpsilon s ε r β≤combinedEpsilon s ε r β := by
  unfold localCombinedEpsilon combinedEpsilon linkLipschitzBudget
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply add_le_add _ le_rfl
  calc
    _≤2056*pathLipschitzBudget s ε:=mul_le_mul_of_nonneg_right (by norm_num : (130:ℝ)≤2056) (pathLipschitzBudget_nonneg hs ε)
    _≤(2056*pathLipschitzBudget s ε)*Real.exp r:=
      (le_mul_of_one_le_right (mul_nonneg (by norm_num) (pathLipschitzBudget_nonneg hs ε)) (Real.one_le_exp hr0))

lemma exists_thermal_local_combined_window {p₀ δ : ℝ} (hp₀ : 0≤p₀) (hδ : 0<δ) :
    ∃B : ℝ,2≤B ∧ ∀β₀, B≤β₀→∀β,β₀/2≤β→
      (p₀*(1+Real.log β₀)^2)^2/β≤1/4096 ∧
      |p₀*(1+Real.log β₀)^2|/Real.sqrt β≤1 ∧
      localCombinedEpsilon (4*β₀) ((p₀*(1+Real.log β₀)^2)^2/β)
        (|p₀*(1+Real.log β₀)^2|/Real.sqrt β) β≤δ := by
  obtain ⟨B,hB,hwindow⟩:=exists_thermal_combined_window hp₀ hδ
  refine ⟨B,hB,?_⟩
  intro β₀ hβ₀ β hβ
  have hh:=hwindow β₀ hβ₀ β hβ
  have hs : 0≤4*β₀:=by have h2:=hB.trans hβ₀;linarith only [h2]
  have hr : 0≤|p₀*(1+Real.log β₀)^2|/Real.sqrt β:=div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  exact ⟨hh.1,hh.2.1,(localCombinedEpsilon_le_combined hs hr _ _).trans hh.2.2⟩

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonAveragedBlock SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonAveragedPaths WilsonFiniteKernelExtraction WilsonKernelCompletion WilsonReferenceSourceComparison
open SU2WilsonAveragedRooted
open Mettapedia.ProbabilityTheory.GaussianQuadraticMoments Mettapedia.ProbabilityTheory.GaussianNonlinearSources

lemma exists_local_kernel_haar_comparison {s ε : ℝ} (hs : 0≤s) (hε : 0≤ε) (hε1 : ε≤1/4096) :
    ∃F : ∀n : ℕ,Link 4 n→C(Field (doubleIndex n),ℝ),
      (∀n l (G : Site 4 (doubleIndex n)→SU2) U,F n l (gaugeAct G U)=F n l U) ∧
      (∀n l,WilsonLocalResponse.DependsOn (pathSupport n l) (F n l)) ∧
      (∀n l U,|F n l U|≤(s/2+424)*(2048*ε)^2) ∧
      (∀n (U : Field (doubleIndex n)),
        (∀p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i=>U (linkAt p i)))≤ε)→
        ∀l : Link 4 n,F n l U=remainder s (mean U l)) ∧
      (∀n (a η : ℝ),0≤a→0≤η→
        WilsonConditionalProjection.PairedHaar.spatialInteractionNorm a η
          (WilsonConditionalProjection.PairedHaar.regroupInteraction (pathSupport n) (F n))≤
          130*((s/2+424)*(2048*ε)^2)*Real.exp (160*a+1920*η)) ∧
      ∀ (n j : ℕ) (β r : ℝ), 0 < β → 0 ≤ r → r ≤ 1 → ∀ (V : Field n) (w : RootConfig n)
        (O : RootIndex n→Vector ≃ₗᵢ[ℝ] Vector) (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ),
        0 ≤ t → t < 1 →
        (∀m : Noise n→ℝ,
          |Real.log (∫z,Real.exp (t*β*sourceEnergy3 n j T m z)
            ∂(realLaw (β • precision n j)).tilted (fun z=>-localKernelHaarCompletion F n V w O r z))-
            β*sourceMinimumShift n j T t m-Real.log (entropyRatio n j T β t)|≤
            (130*pathLipschitzBudget s ε+64*Real.exp 2*r)*(∑i,|sourceCenter n j T t m i|)+
            (9*(T.card:ℝ))*noisePrice (1-t) (Real.sqrt t*(localCombinedEpsilon s ε r β*responseBudget))) ∧
          Real.log (∫z,Real.exp (t*β*sourceEnergy3 n j T 0 z)
            ∂(realLaw (β • precision n j)).tilted (fun z=>-localKernelHaarCompletion F n V w O r z))≤
            (9*(T.card:ℝ))*(-Real.log (1-t)/2+
              noisePrice (1-t) (Real.sqrt t*(localCombinedEpsilon s ε r β*responseBudget))) := by
  obtain ⟨F,hgi,hb,he,hl,hsupp⟩:=exists_local_kernel_factors hs hε hε1
  refine ⟨F,hgi,hsupp,hb,he,?_,?_⟩
  · intro n a η ha hη
    exact local_kernel_spatial_norm hs ha hη F hb n
  intro n j β r hβ hr0 hr V w O T t ht ht1
  exact local_kernel_haar_sources hs hβ hr0 hr F hb hl n j V w O T t ht ht1


/-- The concrete kernel-plus-Haar completion retains its own nonlinear
infimum shift. This is still the explicitly declared auxiliary law. -/
lemma local_kernel_haar_entropy_at_minimum {s ε β r : ℝ} (hs : 0≤s) (hβ : 0<β) (hr0 : 0≤r) (hr : r≤1)
    (F : ∀n : ℕ,Link 4 n→C(Field (doubleIndex n),ℝ))
    (hFb : ∀n l U,|F n l U|≤(s/2+424)*(2048*ε)^2)
    (hFl : ∀n l U V,|F n l U-F n l V|≤pathLipschitzBudget s ε*
      (∑b : SU2WilsonAveragedCurvature.PathIndex,‖quaternion (SU2WilsonAveragedPaths.path U l b)-
        quaternion (SU2WilsonAveragedPaths.path V l b)‖))
    (n j : ℕ) (V : Field n) (w : RootConfig n) (O : RootIndex n→Vector ≃ₗᵢ[ℝ] Vector)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (ht : 0≤t) (ht1 : t<1) (m : Noise n→ℝ) :
    Real.log (∫z,Real.exp (t*β*sourceEnergy3 n j T m z)
      ∂(realLaw (β • precision n j)).tilted (fun z=>-localKernelHaarCompletion F n V w O r z))-
      realMinimumShift (β • precision n j) (Real.sqrt β • sourceRows j T) t m
        (localKernelHaarCompletion F n V w O r)≤
      Real.log (entropyRatio n j T β t)+
      2*(130*pathLipschitzBudget s ε+64*Real.exp 2*r)*(∑i,|sourceCenter n j T t m i|)+
      (9*(T.card:ℝ))*noisePrice (1-t) (Real.sqrt t*(localCombinedEpsilon s ε r β*responseBudget)) := by
  obtain ⟨hc,hb,hl⟩:=localKernelHaarCompletion_data hs hr0 hr F hFb hFl n V w O
  have hL : 0≤130*pathLipschitzBudget s ε+64*Real.exp 2*r:=
    add_nonneg (mul_nonneg (by norm_num) (pathLipschitzBudget_nonneg hs ε)) (by positivity)
  have hE : 0≤localCombinedEpsilon s ε r β:=div_nonneg hL (Real.sqrt_nonneg _)
  have heq : localCombinedEpsilon s ε r β*Real.sqrt β=130*pathLipschitzBudget s ε+64*Real.exp 2*r:=
    div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr hβ))
  have hh:=completion_source_entropy_at_minimum n j T hβ ht ht1 hE m
    (localKernelHaarCompletion F n V w O r) hc.measurable hb
    (fun x y=>by rw [heq];exact hl x y)
  simpa only [heq] using hh

end Mettapedia.QuantumTheory.YangMills.WilsonHaarCompletion
