import Mettapedia.QuantumTheory.YangMills.WilsonHaarSchurResponse
import Mettapedia.QuantumTheory.YangMills.WilsonFiniteKernelExtraction

/-!
# Current-step Wilson kernel response with a local bad-dispersion ledger

At every flat fine field the actual finite-parameter normalizer has a
nonnegative second contact bounded by `16384` times physical curvature.
For `alpha >= 4`, `delta >= 0` and a minimizing lift of the complete
current Gaussian form this is at most `294912` times the current Schur
cost, independently of volume, finer
depth and nonnegative kernel width. Its beta-normalized size is at most
epsilon once beta is at least `294912 / epsilon`.

The extracted nonlinear kernel remainder is treated locally at each coarse
link. For `s >= 0` and `0 <= epsilon <= 1/4096`, contributions with
path-mean defect at most `2048 * epsilon` have sum at most
`4210688 * (s+424) * epsilon` times physical fine tangent mass.
Every other contribution remains in an explicit nonnegative local ledger.
A bad contribution has a curvature witness among at most 256 nearby fine
plaquettes. No event requiring the entire lattice to be regular is used.

All response observables are measurable and integrable under every finite
law. Their local decomposition therefore passes to the full actual current
conditional law, with its generated prior and normalization unchanged.
For `4 <= alpha`, `4 <= delta <= 8`, flat retained background and the
frozen-width window, the good part of the beta-normalized current response
is at most `(3638034432 / gamma) * p^2 / beta` times boundary counting mass,
where `gamma = uniformConditionalRate 4`. Constants precede volume and
finer depth. The prior index denotes `j+1` finer Gaussian eliminations
with their common alpha; it is not a varying-coupling nonlinear induction.

Only the flat normalizer contact is bounded here by the kinetic Schur
cost. The local thermal estimate uses counting mass; no forward mass gap
or conversion to a kinetic-relative nonlinear bound is inferred. The bad
ledger, generated-prior contact, score variance, regional normalization
and spatially weighted estimates remain obligations for a signed reserve.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 512
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion InnerProductSpace Topology ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonCurrentKernelResponse
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedBlock SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedFixedRoot SU2WilsonAveragedHaarHistory SU2WilsonAveragedLaplace
open SU2WilsonAveragedNormalizer SU2WilsonAveragedNormalizerHessian SU2WilsonAveragedHaarQuadratic
open SU2WilsonAveragedSmallFieldHessian SU2WilsonAveragedPaths WilsonFiniteKernelExtraction
open WilsonFlatKineticComparison WilsonFlatKineticElimination WilsonFlatGaussianSources
open MaxwellAveragedBlock (cellPoint)
open SU2WilsonAveragedHessian SU2WilsonAveragedFiniteEnergy

private lemma deriv2_le_of_eventually_le {f g : ℝ→ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) (he : f 0=g 0) (hle : ∀ᶠt in 𝓝 (0:ℝ),f t≤g t) :
    deriv (deriv f) 0≤deriv (deriv g) 0 := by
  have hm : IsLocalMin (fun t=>g t-f t) 0 := by
    change ∀ᶠt in 𝓝 (0:ℝ),g 0-f 0≤g t-f t
    filter_upwards [hle] with t ht
    rw [he,sub_self]
    exact sub_nonneg.mpr ht
  have h2 := Mettapedia.Analysis.second_derivative_nonneg_of_isLocalMin hm (hg.sub hf).continuousAt
  have hlin := Mettapedia.Analysis.deriv_deriv_linearCombination hg hf 1 (-1)
  simp only [one_mul,neg_one_mul] at hlin
  change deriv (deriv (fun t=>g t-f t)) 0=_ at hlin
  rw [hlin] at h2
  linarith only [h2]

lemma normalizer_nonneg (n : ℕ) {s : ℝ} (hs : 0≤s) (U : Field (doubleIndex n)) :
    0≤historyNormalizerRemainder n s 0 U := sum_nonneg (fun l _=>radialRemainder_nonneg hs (norm_mean_le U l))

lemma normalizer_zero {n : ℕ} (s : ℝ) (U : Field (doubleIndex n))
    (hU : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U=0) : historyNormalizerRemainder n s 0 U=0 := by
  change (∑l : Link 4 n,radialRemainder s ‖mean U l‖)=0
  apply Finset.sum_eq_zero
  intro l _
  rw [SU2WilsonAveragedEntropy.zero_action_mean U hU l,norm_quaternion]
  unfold radialRemainder
  ring

private lemma eventually_centered_of_flat {n : ℕ} (U : ℝ→Field (doubleIndex n))
    (hU : ∀e,ContDiff ℝ 2 (fun t=>quaternion (U t e)))
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (U 0)=0) :
    ∀ᶠt in 𝓝 (0:ℝ),∀l : Link 4 n,(1/2:ℝ)≤‖mean (U t) l‖ := by
  apply Filter.eventually_all.mpr
  intro l
  have hc : Tendsto (fun t : ℝ=>‖mean (U t) l‖) (𝓝 (0:ℝ)) (𝓝 ‖mean (U 0) l‖) :=
    (contDiff_mean_curve U hU l).continuous.norm.continuousAt.tendsto
  have hn : ‖mean (U 0) l‖=1 := by
    rw [SU2WilsonAveragedEntropy.zero_action_mean (U 0) hflat l,norm_quaternion]
  rw [hn] at hc
  exact (hc.eventually (eventually_gt_nhds (by norm_num : (1/2:ℝ)<1))).mono (fun _ h=>h.le)

lemma normalizer_second_curvature {n : ℕ} {s : ℝ} (hs : 0≤s)
    (U : ℝ→Field (doubleIndex n)) (hU : ∀e,ContDiff ℝ 2 (fun t=>quaternion (U t e)))
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (U 0)=0) :
    0≤deriv (deriv (fun t=>historyNormalizerRemainder n s 0 (U t))) 0 ∧
      deriv (deriv (fun t=>historyNormalizerRemainder n s 0 (U t))) 0≤16384*curvatureJet U := by
  have hn (l : Link 4 n) : mean (U 0) l≠0 := by
    rw [SU2WilsonAveragedEntropy.zero_action_mean (U 0) hflat l]
    exact norm_ne_zero_iff.mp (by rw [norm_quaternion];norm_num)
  have hR : ContDiffAt ℝ 2 (fun t=>historyNormalizerRemainder n s 0 (U t)) 0 :=
    contDiffAt_normalizer_step U hU s hn
  have hS := contDiffAt_action U (fun e=>(hU e).contDiffAt)
  have hz := normalizer_zero s (U 0) hflat
  constructor
  · apply Mettapedia.Analysis.second_derivative_nonneg_of_isLocalMin (hc:=hR.continuousAt)
    change ∀ᶠt in 𝓝 (0:ℝ),historyNormalizerRemainder n s 0 (U 0)≤historyNormalizerRemainder n s 0 (U t)
    exact Filter.Eventually.of_forall (fun t=>by rw [hz];exact normalizer_nonneg n hs _)
  have hle := (eventually_centered_of_flat U hU hflat).mono
    (fun t ht=>sum_radialRemainder_le hs (U t) ht)
  have h0 : historyNormalizerRemainder n s 0 (U 0)=16384*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (U 0) := by
    rw [hz,hflat,mul_zero]
  have h := deriv2_le_of_eventually_le hR (contDiffAt_const.mul hS) h0 hle
  rw [deriv2_const_mul] at h
  have hj := (wilson_hessian_of_flat_curve U hU hflat).deriv
  change deriv (deriv (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (U t))) 0=curvatureJet U at hj
  rwa [hj] at h

lemma normalizer_contact_current {α δ s : ℝ} (hα : 4≤α) (hδ : 0≤δ) (hs : 0≤s)
    (n j : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (A : WilsonFlatGaussianSources.BoundaryTangent n) (m : Tangent n)
    (hm : WilsonFlatGaussianSources.currentRows n j α δ V m=
      -(WilsonFlatGaussianSources.currentRows n j α δ V).range.starProjection
        (WilsonFlatGaussianSources.parentRows n j δ A)) :
    0≤deriv (deriv (fun t=>historyNormalizerRemainder n s 0 (leftVariation (referenceLift V) (rootJet n m) t))) 0 ∧
      deriv (deriv (fun t=>historyNormalizerRemainder n s 0 (leftVariation (referenceLift V) (rootJet n m) t))) 0≤
        294912*currentGeneratedQuadratic n j α δ V A := by
  have hf : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (referenceLift V)=0 := by
    rw [SU2WilsonAssembly.ScaleTwo.totalAction_referenceLift,hV,mul_zero]
  have h := normalizer_second_curvature hs (leftVariation (referenceLift V) (rootJet n m)) (contDiff_leftVariation _ _)
    (by simpa only [leftVariation_zero] using hf)
  have hj : curvatureJet (leftVariation (referenceLift V) (rootJet n m))=fieldEnergy (referenceLift V) (rootJet n m) :=
    curvatureJet_leftVariation _ hf _ (rootJet_re_zero n m)
  rw [hj] at h
  have hg := currentPrior_curvature_le hα hδ n j V hV A m
  rw [currentStationary_cost n j α δ V A m hm] at hg
  exact ⟨h.1,h.2.trans (by linarith only [hg])⟩

lemma actual_current_normalizer_contact {α δ β : ℝ} (hα : 4≤α) (hδ : 0≤δ) (hβ : 0≤β)
    (n j : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (A : WilsonFlatGaussianSources.BoundaryTangent n) (m : Tangent n)
    (hm : WilsonFlatGaussianSources.currentRows n j α δ V m=
      -(WilsonFlatGaussianSources.currentRows n j α δ V).range.starProjection
        (WilsonFlatGaussianSources.parentRows n j δ A)) :
    0≤deriv (deriv (fun t=>SU2WilsonAveragedClassical.jointCost β δ
      (WilsonHaarSchurResponse.coarseRay n V A t) (leftVariation (referenceLift V) (rootJet n m) t)-
      β*SU2WilsonAveragedClassical.classicalAction δ
      (WilsonHaarSchurResponse.coarseRay n V A t) (leftVariation (referenceLift V) (rootJet n m) t))) 0 ∧
    deriv (deriv (fun t=>SU2WilsonAveragedClassical.jointCost β δ
      (WilsonHaarSchurResponse.coarseRay n V A t) (leftVariation (referenceLift V) (rootJet n m) t)-
      β*SU2WilsonAveragedClassical.classicalAction δ
      (WilsonHaarSchurResponse.coarseRay n V A t) (leftVariation (referenceLift V) (rootJet n m) t))) 0≤
        294912*currentGeneratedQuadratic n j α δ V A := by
  have he : (fun t=>SU2WilsonAveragedClassical.jointCost β δ
      (WilsonHaarSchurResponse.coarseRay n V A t) (leftVariation (referenceLift V) (rootJet n m) t)-
      β*SU2WilsonAveragedClassical.classicalAction δ
      (WilsonHaarSchurResponse.coarseRay n V A t) (leftVariation (referenceLift V) (rootJet n m) t))=
      (fun t=>historyNormalizerRemainder n (δ*β) 0 (leftVariation (referenceLift V) (rootJet n m) t)) :=
    funext (fun t=>jointCost_sub_classicalAction β δ _ _)
  rw [he]
  exact normalizer_contact_current hα hδ (mul_nonneg hδ hβ) n j V hV A m hm

lemma normalizer_contact_current_small {α δ s ε β : ℝ} (hα : 4≤α) (hδ : 0≤δ) (hs : 0≤s)
    (hε : 0<ε) (hβ : 294912/ε≤β) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : WilsonFlatGaussianSources.BoundaryTangent n)
    (m : Tangent n) (hm : WilsonFlatGaussianSources.currentRows n j α δ V m=
      -(WilsonFlatGaussianSources.currentRows n j α δ V).range.starProjection
        (WilsonFlatGaussianSources.parentRows n j δ A)) :
    0≤(deriv (deriv (fun t=>historyNormalizerRemainder n s 0 (leftVariation (referenceLift V) (rootJet n m) t))) 0)/β ∧
      (deriv (deriv (fun t=>historyNormalizerRemainder n s 0 (leftVariation (referenceLift V) (rootJet n m) t))) 0)/β≤
        ε*currentGeneratedQuadratic n j α δ V A := by
  have hβpos : 0<β := (div_pos (by norm_num) hε).trans_le hβ
  have h := normalizer_contact_current hα hδ hs n j V hV A m hm
  refine ⟨div_nonneg h.1 hβpos.le,(div_le_iff₀ hβpos).mpr ?_⟩
  have hc : 294912≤ε*β := by simpa only [mul_comm β ε] using (div_le_iff₀ hε).mp hβ
  have hG := currentGeneratedQuadratic_nonneg n j α δ V A
  have hm := mul_le_mul_of_nonneg_right hc hG
  exact h.2.trans (by nlinarith only [hm])

private def walkExtension {n : ℕ} (Q : Link 4 n→ℍ) (x : Site 4 n) : List (Fin 4)→ℍ
  | []=>1
  | μ::ds=>Q (x,μ)*walkExtension Q (x+step μ) ds

private lemma walkExtension_eq {n : ℕ} (U : Field n) (x : Site 4 n) (ds : List (Fin 4)) :
    walkExtension (fun e=>quaternion (U e)) x ds=quaternion (walk U x ds) := by
  induction ds generalizing x with
  | nil=>simp only [walkExtension,walk,quaternion_one]
  | cons μ ds ih=>rw [walkExtension,walk,quaternion_mul,ih]

private lemma contDiff_walkExtension {n : ℕ} (x : Site 4 n) (ds : List (Fin 4)) :
    ContDiff ℝ ω (fun Q : Link 4 n→ℍ=>walkExtension Q x ds) := by
  induction ds generalizing x with
  | nil=>exact contDiff_const
  | cons μ ds ih=>exact (by fun_prop : ContDiff ℝ ω (fun Q : Link 4 n→ℍ=>Q (x,μ))).mul (ih _)

private def meanExtension {n : ℕ} (Q : Link 4 (doubleIndex n)→ℍ) (l : Link 4 n) : ℍ :=
  (1/16:ℝ) • ∑ε : MaxwellAveragedBlock.Cell 4,
    walkExtension Q (doubleSite l.1) (directions ε)*Q (cellPoint l.1 ε,l.2)*
      Q (cellPoint l.1 ε+step l.2,l.2)*
        star (walkExtension Q (doubleSite (l.1+step l.2)) (directions ε))

private lemma meanExtension_eq {n : ℕ} (U : Field (doubleIndex n)) (l : Link 4 n) :
    meanExtension (fun e=>quaternion (U e)) l=mean U l := by
  unfold meanExtension mean path connector
  simp only [walkExtension_eq,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star]

private lemma contDiff_meanExtension {n : ℕ} (l : Link 4 n) :
    ContDiff ℝ ω (fun Q : Link 4 (doubleIndex n)→ℍ=>meanExtension Q l) := by
  unfold meanExtension
  apply ContDiff.const_smul
  apply ContDiff.sum
  intro ε _
  exact (((contDiff_walkExtension _ _).mul (by fun_prop)).mul (by fun_prop)).mul
    ((starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (contDiff_walkExtension _ _))

private def remainderExtension {n : ℕ} (s : ℝ) (a : Link 4 (doubleIndex n)→Vector)
    (l : Link 4 n) (p : ℝ×(Link 4 (doubleIndex n)→ℍ)) : ℝ :=
  WilsonFiniteKernelExtraction.remainder s
    (meanExtension (fun e=>quaternion (expChart (p.1 • a e))*p.2 e) l)

private lemma contDiff_remainderExtension {n : ℕ} (s : ℝ) (a : Link 4 (doubleIndex n)→Vector)
    (l : Link 4 n) : ContDiff ℝ 2 (remainderExtension s a l) := by
  apply (contDiff_remainder s 2).comp
  apply (contDiff_meanExtension l).of_le (by simp) |>.comp
  apply contDiff_pi.mpr
  intro e
  exact ((contDiff_quaternion_expChart.comp (by fun_prop)).mul (by fun_prop)).of_le (by simp)

/-- Actual one-link term in the second variation of the extracted polar-kernel remainder. -/
def localContact {n : ℕ} (s : ℝ) (a : Link 4 (doubleIndex n)→Vector)
    (U : Field (doubleIndex n)) (l : Link 4 n) : ℝ :=
  deriv (deriv (fun t=>WilsonFiniteKernelExtraction.remainder s
    (mean (fun e=>linkGeodesic (U e) (a e) t) l))) 0

private lemma localContact_eq {n : ℕ} (s : ℝ) (a : Link 4 (doubleIndex n)→Vector)
    (U : Field (doubleIndex n)) (l : Link 4 n) :
    localContact s a U l=fderiv ℝ (fderiv ℝ (remainderExtension s a l))
      (0,fun e=>quaternion (U e)) (1,0) (1,0) := by
  have h:=deriv2_ray (contDiff_remainderExtension s a l)
    (0,fun e=>quaternion (U e)) (1,0) 0
  simp only [zero_smul,add_zero] at h
  have he : (fun t : ℝ=>remainderExtension s a l
      ((0,fun e=>quaternion (U e))+t • (1,0)))=
      (fun t=>WilsonFiniteKernelExtraction.remainder s
        (mean (fun e=>linkGeodesic (U e) (a e) t) l)) := by
    funext t
    simp only [remainderExtension,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_one,smul_zero,zero_add,add_zero]
    simp_rw [←quaternion_mul]
    exact congrArg (WilsonFiniteKernelExtraction.remainder s) (meanExtension_eq _ l)
  rw [he] at h
  exact h

lemma localContact_continuous {n : ℕ} (s : ℝ) (a : Link 4 (doubleIndex n)→Vector) (l : Link 4 n) :
    Continuous (fun U : Field (doubleIndex n)=>localContact s a U l) := by
  have hc := ((contDiff_remainderExtension s a l).fderiv_right
    (by norm_num : (1:ℕ∞ω)+1≤2)).continuous_fderiv (by norm_num)
  simp_rw [localContact_eq]
  have hp : Continuous (fun U : Field (doubleIndex n)=>( (0:ℝ),fun e=>quaternion (U e))) := by fun_prop
  exact ((hc.comp hp).clm_apply continuous_const).clm_apply continuous_const

lemma localContact_bound {n : ℕ} {s ε : ℝ} (hs : 0≤s) (hε1 : ε≤1/4096)
    (a : Link 4 (doubleIndex n)→Vector) (U : Field (doubleIndex n)) (l : Link 4 n)
    (hgood : 1-‖mean U l‖≤2048*ε) :
    |localContact s a U l|≤(s+424)*(2048*ε)*
      ∑κ : PathIndex,(pathBudget (fun e=>‖a e‖) l κ)^2 := by
  have hhalf : (1/2:ℝ)≤‖mean U l‖ := by linarith only [hgood,hε1]
  have h := remainder_path_second_le (fun t e=>linkGeodesic (U e) (a e) t)
    (fun e=>‖a e‖) 0 (fun e=>unitCurveJet_linkGeodesic (U e) (a e) 0) hs l
    (by simpa only [linkGeodesic,zero_smul,expChart_zero,one_mul] using hhalf)
  change |localContact s a U l|≤_
  apply h.trans
  have he : (fun e=>linkGeodesic (U e) (a e) 0)=U := by
    funext e; simp only [linkGeodesic,zero_smul,expChart_zero,one_mul]
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hgood (by linarith only [hs])) (sum_nonneg (fun _ _=>sq_nonneg _))

/-- Local large-dispersion pieces are separated at their own coarse links. -/
def goodContact {n : ℕ} (s ε : ℝ) (a : Link 4 (doubleIndex n)→Vector)
    (U : Field (doubleIndex n)) : ℝ :=
  ∑l : Link 4 n,if 1-‖mean U l‖≤2048*ε then |localContact s a U l| else 0

def badContact {n : ℕ} (s ε : ℝ) (a : Link 4 (doubleIndex n)→Vector)
    (U : Field (doubleIndex n)) : ℝ :=
  ∑l : Link 4 n,if 1-‖mean U l‖≤2048*ε then 0 else |localContact s a U l|

lemma goodContact_nonneg {n : ℕ} (s ε : ℝ) (a : Link 4 (doubleIndex n)→Vector)
    (U : Field (doubleIndex n)) : 0≤goodContact s ε a U :=
  sum_nonneg (fun l _=>by split_ifs <;> positivity)

lemma badContact_nonneg {n : ℕ} (s ε : ℝ) (a : Link 4 (doubleIndex n)→Vector)
    (U : Field (doubleIndex n)) : 0≤badContact s ε a U :=
  sum_nonneg (fun l _=>by split_ifs <;> positivity)

lemma contact_decomposition {n : ℕ} (s ε : ℝ) (a : Link 4 (doubleIndex n)→Vector)
    (U : Field (doubleIndex n)) :
    (∑l : Link 4 n,|localContact s a U l|)=goodContact s ε a U+badContact s ε a U := by
  rw [goodContact,badContact,←sum_add_distrib]
  apply sum_congr rfl
  intro l _
  split_ifs <;> simp

lemma goodContact_bound {n : ℕ} {s ε : ℝ} (hs : 0≤s) (hε : 0≤ε) (hε1 : ε≤1/4096)
    (a : Link 4 (doubleIndex n)→Vector) (U : Field (doubleIndex n)) :
    goodContact s ε a U≤4210688*(s+424)*ε*(∑e,‖a e‖^2) := by
  calc
    _≤∑l : Link 4 n,(s+424)*(2048*ε)*∑κ : PathIndex,(pathBudget (fun e=>‖a e‖) l κ)^2 := by
      apply sum_le_sum
      intro l _
      split_ifs with h
      · exact localContact_bound hs hε1 a U l h
      · exact mul_nonneg (mul_nonneg (by linarith only [hs]) (mul_nonneg (by norm_num) hε))
          (sum_nonneg (fun _ _=>sq_nonneg _))
    _=(s+424)*(2048*ε)*(∑l : Link 4 n,∑κ : PathIndex,(pathBudget (fun e=>‖a e‖) l κ)^2) :=
      (mul_sum ..).symm
    _≤(s+424)*(2048*ε)*(2056*MaxwellAveragedGap.mass (fun e=>‖a e‖)) :=
      mul_le_mul_of_nonneg_left (sum_pathBudget_sq_le _) (by positivity)
    _= _ :=by unfold MaxwellAveragedGap.mass;ring

lemma local_bad_has_witness {n : ℕ} {ε : ℝ} (hε : 0≤ε)
    (U : Field (doubleIndex n)) (l : Link 4 n) (hbad : 2048*ε<1-‖mean U l‖) :
    ∃p∈meanCurvatureNeighborhood l,ε/32<SU2WilsonBlockIntegration.potential (holonomy (fun i=>U (linkAt p i))) := by
  by_contra hn
  have hsmall (p : Plaquette 4 (doubleIndex n)) (hp : p∈meanCurvatureNeighborhood l) :
      SU2WilsonBlockIntegration.potential (holonomy (fun i=>U (linkAt p i)))≤ε/32 := by
    exact le_of_not_gt (fun h=>hn ⟨p,hp,h⟩)
  have hs : (∑p∈meanCurvatureNeighborhood l,SU2WilsonBlockIntegration.potential (holonomy (fun i=>U (linkAt p i))))≤8*ε := by
    calc
      _≤∑_p∈meanCurvatureNeighborhood l,ε/32 := sum_le_sum hsmall
      _=((meanCurvatureNeighborhood l).card:ℝ)*(ε/32) := by simp
      _≤256*(ε/32) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_meanCurvatureNeighborhood_le l) (by positivity)
      _=8*ε := by ring
  have hd := norm_defect_le_meanDefect U l
  have hl := meanDefect_local_curvature_le U l
  nlinarith only [hbad,hs,hd,hl]

lemma goodContact_measurable {n : ℕ} (s ε : ℝ) (a : Link 4 (doubleIndex n)→Vector) :
    Measurable (goodContact s ε a) := by
  unfold goodContact
  apply Finset.measurable_sum
  intro l _
  exact Measurable.ite (isClosed_le (continuous_const.sub (continuous_mean l).norm)
    continuous_const).measurableSet (localContact_continuous s a l).abs.measurable measurable_const

lemma badContact_measurable {n : ℕ} (s ε : ℝ) (a : Link 4 (doubleIndex n)→Vector) :
    Measurable (badContact s ε a) := by
  unfold badContact
  apply Finset.measurable_sum
  intro l _
  exact Measurable.ite (isClosed_le (continuous_const.sub (continuous_mean l).norm)
    continuous_const).measurableSet measurable_const (localContact_continuous s a l).abs.measurable

lemma contact_sum_integrable {n : ℕ} (s : ℝ) (a : Link 4 (doubleIndex n)→Vector)
    (μ : Measure (Field (doubleIndex n))) [IsFiniteMeasure μ] :
    Integrable (fun U=>∑l : Link 4 n,|localContact s a U l|) μ := by
  have hc : Continuous (fun U : Field (doubleIndex n)=>∑l : Link 4 n,|localContact s a U l|) :=
    continuous_finsetSum _ (fun l _=>(localContact_continuous s a l).abs)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma goodContact_integrable {n : ℕ} (s ε : ℝ) (a : Link 4 (doubleIndex n)→Vector)
    (μ : Measure (Field (doubleIndex n))) [IsFiniteMeasure μ] : Integrable (goodContact s ε a) μ := by
  apply (contact_sum_integrable s a μ).mono_nonneg (goodContact_measurable s ε a).aestronglyMeasurable
    (Filter.Eventually.of_forall (goodContact_nonneg s ε a))
  exact Filter.Eventually.of_forall (fun U=>by
    rw [contact_decomposition]
    exact le_add_of_nonneg_right (badContact_nonneg s ε a U))

lemma badContact_integrable {n : ℕ} (s ε : ℝ) (a : Link 4 (doubleIndex n)→Vector)
    (μ : Measure (Field (doubleIndex n))) [IsFiniteMeasure μ] : Integrable (badContact s ε a) μ := by
  apply (contact_sum_integrable s a μ).mono_nonneg (badContact_measurable s ε a).aestronglyMeasurable
    (Filter.Eventually.of_forall (badContact_nonneg s ε a))
  exact Filter.Eventually.of_forall (fun U=>by
    rw [contact_decomposition]
    exact le_add_of_nonneg_left (goodContact_nonneg s ε a U))

lemma goodContact_expectation_bound {n : ℕ} {s ε : ℝ} (hs : 0≤s) (hε : 0≤ε) (hε1 : ε≤1/4096)
    (a : Link 4 (doubleIndex n)→Vector) (μ : Measure (Field (doubleIndex n))) [IsProbabilityMeasure μ] :
    (∫U,goodContact s ε a U ∂μ)≤4210688*(s+424)*ε*(∑e,‖a e‖^2) := by
  have hh:=integral_mono (goodContact_integrable s ε a μ)
    (integrable_const (μ:=μ) (4210688*(s+424)*ε*(∑e,‖a e‖^2))) (goodContact_bound hs hε hε1 a)
  simpa only [integral_const,probReal_univ,one_smul] using hh

lemma fullContact_expectation_bound {n : ℕ} {s ε : ℝ} (hs : 0≤s) (hε : 0≤ε) (hε1 : ε≤1/4096)
    (a : Link 4 (doubleIndex n)→Vector) (μ : Measure (Field (doubleIndex n))) [IsProbabilityMeasure μ] :
    (∫U,∑l : Link 4 n,|localContact s a U l| ∂μ)≤
      4210688*(s+424)*ε*(∑e,‖a e‖^2)+∫U,badContact s ε a U ∂μ := by
  simp_rw [contact_decomposition s ε a]
  rw [integral_add (goodContact_integrable s ε a μ) (badContact_integrable s ε a μ)]
  exact add_le_add (goodContact_expectation_bound hs hε hε1 a μ) (le_refl _)

lemma current_goodContact_thermal {α δ β₀ β p : ℝ} (hα : 4≤α) (hδ : 4≤δ)
    (hδ8 : δ≤8) (hβ₀ : 0≤β₀) (hβ : 1≤β) (hwindow : β₀≤2*β)
    (hsmall : p^2/β≤1/4096) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : WilsonFlatGaussianSources.BoundaryTangent n)
    (m : Tangent n) (hm : WilsonFlatGaussianSources.currentRows n j α δ V m=
      -(WilsonFlatGaussianSources.currentRows n j α δ V).range.starProjection
        (WilsonFlatGaussianSources.parentRows n j δ A))
    (μ : Measure (Field (doubleIndex n))) [IsProbabilityMeasure μ] :
    β⁻¹*(∫U,goodContact (4*β₀) (p^2/β) (WilsonFlatGaussianSources.rootVectorL n m) U ∂μ)≤
      (3638034432/SU2WilsonAveragedStiffness.uniformConditionalRate 4)*(p^2/β)*SU2HaarLaplace.coordinateMass A := by
  have hβpos : 0<β := by linarith only [hβ]
  have hh:=goodContact_expectation_bound (s:=4*β₀) (ε:=p^2/β) (mul_nonneg (by norm_num) hβ₀)
    (div_nonneg (sq_nonneg p) hβpos.le) hsmall (WilsonFlatGaussianSources.rootVectorL n m) μ
  rw [WilsonFlatGaussianSources.rootVectorL_mass] at hh
  have hc : 4*β₀+424≤432*β := by linarith only [hwindow,hβ]
  have hshift := WilsonFlatGaussianSources.currentShift_mass_le hα hδ n j V hV A m hm
  have hγpos : 0<SU2WilsonAveragedStiffness.uniformConditionalRate 4 :=
    SU2WilsonAveragedStiffness.uniformConditionalRate_pos (by norm_num)
  have hm : SU2HaarLaplace.coordinateMass m≤
      (2/SU2WilsonAveragedStiffness.uniformConditionalRate 4)*SU2HaarLaplace.coordinateMass A := by
    have hA : 0≤SU2HaarLaplace.coordinateMass A := by unfold SU2HaarLaplace.coordinateMass;positivity
    have hh:=mul_le_mul_of_nonneg_right hδ8 hA
    have hb : SU2HaarLaplace.coordinateMass m*SU2WilsonAveragedStiffness.uniformConditionalRate 4≤
        2*SU2HaarLaplace.coordinateMass A := by nlinarith only [hshift,hh]
    have hd := (le_div_iff₀ hγpos).mpr hb
    simpa only [div_mul_eq_mul_div] using hd
  have hm0 : 0≤SU2HaarLaplace.coordinateMass m := by unfold SU2HaarLaplace.coordinateMass;positivity
  calc
    _≤β⁻¹*(4210688*(4*β₀+424)*(p^2/β)*SU2HaarLaplace.coordinateMass m) :=
      mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hβpos.le)
    _≤β⁻¹*(4210688*(432*β)*(p^2/β)*((2/SU2WilsonAveragedStiffness.uniformConditionalRate 4)*SU2HaarLaplace.coordinateMass A)) := by
      gcongr
    _= _ := by field_simp;ring

lemma sum_localContact_eq {n : ℕ} (s : ℝ) (a : Link 4 (doubleIndex n)→Vector)
    (U : Field (doubleIndex n)) :
    (∑l : Link 4 n,localContact s a U l)=
      deriv (deriv (fun t=>∑l : Link 4 n,WilsonFiniteKernelExtraction.remainder s
        (mean (fun e=>linkGeodesic (U e) (a e) t) l))) 0 := by
  let f (l : Link 4 n) (t : ℝ) := WilsonFiniteKernelExtraction.remainder s
    (mean (fun e=>linkGeodesic (U e) (a e) t) l)
  have hF (l : Link 4 n) : ContDiff ℝ 2 (f l) :=
    (WilsonFiniteKernelExtraction.contDiff_remainder s 2).comp
      (contDiff_mean_curve (fun t e=>linkGeodesic (U e) (a e) t)
        (fun e=>(unitCurveJet_linkGeodesic (U e) (a e) 0).smooth) l)
  have hf (l : Link 4 n) : ∀ᶠt : ℝ in 𝓝 (0:ℝ),DifferentiableAt ℝ (f l) t :=
    Filter.Eventually.of_forall (fun t=>(hF l).differentiable (by norm_num) t)
  have hd (l : Link 4 n) : HasDerivAt (deriv (f l)) (deriv (deriv (f l)) 0) 0 :=
    (hF l).differentiable_deriv_two.differentiableAt.hasDerivAt
  exact (hasDerivAt_deriv_sum f (fun l=>deriv (deriv (f l)) 0) hf hd).deriv.symm

lemma totalContact_integrable {n : ℕ} (s : ℝ) (a : Link 4 (doubleIndex n)→Vector)
    (μ : Measure (Field (doubleIndex n))) [IsFiniteMeasure μ] :
    Integrable (fun U=>∑l : Link 4 n,localContact s a U l) μ := by
  have hc : Continuous (fun U : Field (doubleIndex n)=>∑l : Link 4 n,localContact s a U l) :=
    continuous_finsetSum _ (fun l _=>localContact_continuous s a l)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma actual_response_expectation_bound {n : ℕ} {s ε : ℝ} (hs : 0≤s) (hε : 0≤ε) (hε1 : ε≤1/4096)
    (a : Link 4 (doubleIndex n)→Vector) (μ : Measure (Field (doubleIndex n))) [IsProbabilityMeasure μ] :
    |∫U,deriv (deriv (fun t=>∑l : Link 4 n,WilsonFiniteKernelExtraction.remainder s
      (mean (fun e=>linkGeodesic (U e) (a e) t) l))) 0 ∂μ|≤
      4210688*(s+424)*ε*(∑e,‖a e‖^2)+∫U,badContact s ε a U ∂μ := by
  simp_rw [←sum_localContact_eq]
  calc
    _≤∫U,|∑l : Link 4 n,localContact s a U l| ∂μ := abs_integral_le_integral_abs
    _≤∫U,∑l : Link 4 n,|localContact s a U l| ∂μ :=
      integral_mono (totalContact_integrable s a μ).abs (contact_sum_integrable s a μ)
        (fun U=>abs_sum_le_sum_abs _ _)
    _≤_ :=fullContact_expectation_bound hs hε hε1 a μ

lemma actual_response_integrable {n : ℕ} (s : ℝ) (a : Link 4 (doubleIndex n)→Vector)
    (μ : Measure (Field (doubleIndex n))) [IsFiniteMeasure μ] :
    Integrable (fun U=>deriv (deriv (fun t=>∑l : Link 4 n,WilsonFiniteKernelExtraction.remainder s
      (mean (fun e=>linkGeodesic (U e) (a e) t) l))) 0) μ := by
  simp_rw [←sum_localContact_eq]
  exact totalContact_integrable s a μ

lemma conditional_probability (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n),ℝ))
    (hW : ∀U,0<W U) (V : Field n) : IsProbabilityMeasure (conditionalLaw n s W V) :=
  WilsonBlockElimination.isProbabilityMeasure_normalizedLaw _ _
    (fun U=>WilsonKernelTransport.joint_pos volume (kernel n s) W hW (V,U))

/-- The local good contribution under the full normalized conditional law, at the actual kernel calibration. -/
lemma conditional_goodContact_thermal {α δ β₀ β p : ℝ} (hα : 4≤α) (hδ : 4≤δ)
    (hδ8 : δ≤8) (hβ₀ : 0≤β₀) (hβ : 1≤β) (hwindow : β₀≤2*β)
    (hcalibration : δ*β=4*β₀) (hsmall : p^2/β≤1/4096) (n j : ℕ)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀U,0<W U) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : BoundaryTangent n)
    (m : Tangent n) (hm : currentRows n j α δ V m=
      -(currentRows n j α δ V).range.starProjection (parentRows n j δ A)) :
    β⁻¹*(∫U,goodContact (δ*β) (p^2/β) (rootVectorL n m) U ∂conditionalLaw n (δ*β) W V)≤
      (3638034432/SU2WilsonAveragedStiffness.uniformConditionalRate 4)*(p^2/β)*SU2HaarLaplace.coordinateMass A := by
  rw [hcalibration]
  let _:=conditional_probability n (4*β₀) W hW V
  exact current_goodContact_thermal hα hδ hδ8 hβ₀ hβ hwindow hsmall n j V hV A m hm _

/-- The complete extracted-kernel contact under the unconditioned current conditional law. Every bad-link contribution remains explicit. -/
lemma current_response_thermal {α δ β₀ β p : ℝ} (hα : 4≤α) (hδ : 4≤δ)
    (hδ8 : δ≤8) (hβ₀ : 0≤β₀) (hβ : 1≤β) (hwindow : β₀≤2*β)
    (hcalibration : δ*β=4*β₀) (hsmall : p^2/β≤1/4096) (n j : ℕ)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀U,0<W U) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : BoundaryTangent n)
    (m : Tangent n) (hm : currentRows n j α δ V m=
      -(currentRows n j α δ V).range.starProjection (parentRows n j δ A)) :
    β⁻¹*|∫U,deriv (deriv (fun t=>∑l : Link 4 n,WilsonFiniteKernelExtraction.remainder (δ*β)
      (mean (fun e=>linkGeodesic (U e) (rootVectorL n m e) t) l))) 0 ∂conditionalLaw n (δ*β) W V|≤
      (3638034432/SU2WilsonAveragedStiffness.uniformConditionalRate 4)*(p^2/β)*SU2HaarLaplace.coordinateMass A+
        β⁻¹*(∫U,badContact (δ*β) (p^2/β) (rootVectorL n m) U ∂conditionalLaw n (δ*β) W V) := by
  let μ := conditionalLaw n (δ*β) W V
  let _ : IsProbabilityMeasure μ:=conditional_probability n (δ*β) W hW V
  have hβpos : 0<β:=by linarith only [hβ]
  have hsum:=integral_add (goodContact_integrable (δ*β) (p^2/β) (rootVectorL n m) μ)
    (badContact_integrable (δ*β) (p^2/β) (rootVectorL n m) μ)
  have hh : |∫U,∑l : Link 4 n,localContact (δ*β) (rootVectorL n m) U l ∂μ|≤
      (∫U,goodContact (δ*β) (p^2/β) (rootVectorL n m) U ∂μ)+
      (∫U,badContact (δ*β) (p^2/β) (rootVectorL n m) U ∂μ) := by
    calc
      _≤∫U,|∑l : Link 4 n,localContact (δ*β) (rootVectorL n m) U l| ∂μ :=abs_integral_le_integral_abs
      _≤∫U,∑l : Link 4 n,|localContact (δ*β) (rootVectorL n m) U l| ∂μ :=
        integral_mono (totalContact_integrable _ _ μ).abs (contact_sum_integrable _ _ μ)
          (fun U=>abs_sum_le_sum_abs _ _)
      _=_ := by simp_rw [contact_decomposition (δ*β) (p^2/β) (rootVectorL n m)];exact hsum
  simp_rw [←sum_localContact_eq]
  have ht:=mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hβpos.le)
  rw [mul_add] at ht
  exact ht.trans (add_le_add (conditional_goodContact_thermal hα hδ hδ8 hβ₀ hβ hwindow
    hcalibration hsmall n j W hW V hV A m hm) (le_refl _))

/-- The same full-law bound with the actual finer Wilson-generated prior, including its normalization. -/
lemma generated_response_thermal {α β₀ β p : ℝ} (hα : 4≤α) (hα8 : α≤8)
    (hβ₀ : 0≤β₀) (hβ : 1≤β) (hwindow : β₀≤2*β)
    (hcalibration : α*β=4*β₀) (hsmall : p^2/β≤1/4096) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : BoundaryTangent n)
    (m : Tangent n) (hm : currentRows n j α α V m=
      -(currentRows n j α α V).range.starProjection (parentRows n j α A)) :
    β⁻¹*|∫U,deriv (deriv (fun t=>∑l : Link 4 n,WilsonFiniteKernelExtraction.remainder (α*β)
      (mean (fun e=>linkGeodesic (U e) (rootVectorL n m e) t) l))) 0
      ∂conditionalLaw n (α*β) (relativeDensity (doubleIndex n) j β α) V|≤
      (3638034432/SU2WilsonAveragedStiffness.uniformConditionalRate 4)*(p^2/β)*SU2HaarLaplace.coordinateMass A+
        β⁻¹*(∫U,badContact (α*β) (p^2/β) (rootVectorL n m) U
          ∂conditionalLaw n (α*β) (relativeDensity (doubleIndex n) j β α) V) :=
  current_response_thermal hα hα hα8 hβ₀ hβ hwindow hcalibration hsmall n j
    (relativeDensity (doubleIndex n) j β α) (relativeDensity_pos _ _ _ _) V hV A m hm

end Mettapedia.QuantumTheory.YangMills.WilsonCurrentKernelResponse
