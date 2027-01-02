import Mettapedia.QuantumTheory.YangMills.WilsonKineticWinding
import Mettapedia.Analysis.LocalSmoothSeries
import Mettapedia.QuantumTheory.YangMills.WilsonKineticResponse
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Responses of the ordered Wilson winding reference

The infinite integer-path reference is smooth on a fixed positive rotation
chart at every SU(2) background. A local series theorem justifies termwise
Fréchet differentiation there. Polynomial path costs and exponential chart
growth are paid by the actual Fourier coefficient decay, uniformly in
volume and generated depth.

Every finite-order response of the full nonlinear Gram correction has an
explicit factorial budget times `exp(-factorDecayRate * (n+3)/32)`.
The correction and its first response vanish on the entire flat locus.
These are ambient Fréchet responses in simultaneous left exponential
coordinates. They do not assert the ordered-Lie support norm, a comparison
to a nonlinear generated law, or bounds for its normalized source partitions.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
noncomputable section
open Finset Filter
open scoped Classical Topology Quaternion ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonKineticWinding
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedPaths SU2WilsonBlockIntegration SU2WilsonAveragedBlock SU2WilsonAveragedKernel
open WilsonKineticReference WilsonKineticCurvature UnitAddTorus SU2WilsonJets
open Mettapedia.Analysis.ExponentialLattice WilsonKineticResponse

def PathJetBoundAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℍ) (x : E) (L : ℝ) : Prop:=
  ContDiff ℝ ω f ∧ ∀r : ℕ,‖iteratedFDeriv ℝ r f x‖≤L^r*Real.exp (L*‖x‖)

private lemma pathJet_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℍ} {x : E} {L M : ℝ} (hL : 0≤L) (hM : 0≤M)
    (hf : PathJetBoundAt f x L) (hg : PathJetBoundAt g x M) :
    PathJetBoundAt (fun y=>f y*g y) x (L+M) :=by
  refine ⟨hf.1.mul hg.1,fun r=>?_⟩
  have hh:=norm_iteratedFDeriv_mul_envelope hf.1 hg.1 hL hM (Real.exp_pos _).le (Real.exp_pos _).le x hf.2 hg.2 r
  simpa only [←Real.exp_add,←add_mul] using hh

private lemma pathJet_star {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℍ} {x : E} {L : ℝ} (hf : PathJetBoundAt f x L) :
    PathJetBoundAt (fun y=>star (f y)) x L :=by
  refine ⟨(starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp hf.1,fun r=>?_⟩
  exact (norm_star_response hf.1 r).trans (hf.2 r)

private lemma pathJet_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    PathJetBoundAt (fun _ : E=>(1:ℍ)) x 0 :=by
  refine ⟨contDiff_const,fun r=>?_⟩
  simpa only [zero_mul,Real.exp_zero,mul_one] using (jet_one (x:=x)).2 r

private lemma jet_link_at {n : ℕ} (U : Field n) (e : Link 4 n) (A₀ : Tangent n) :
    PathJetBoundAt (fun A=>quaternion (rotate U A e)) A₀ 1 :=by
  let s:=[(tangentEvaluation e,U e)]
  have he : (fun A=>quaternion (rotate U A e))=orderedExpWord s :=by
    funext A
    simp [s,rotate,orderedExpWord,quaternion_mul,quaternion_expChart,tangentEvaluation]
  rw [he]
  refine ⟨contDiff_orderedExpWord s,fun k=>?_⟩
  have hh:=norm_iteratedFDeriv_orderedExpWord s (by
    intro a ha;simp only [s,List.mem_singleton] at ha;subst a;exact norm_tangentEvaluation_le e) A₀ k
  simpa [s] using hh

private lemma jet_walk_at {n : ℕ} (U : Field n) (x : Site 4 n) (ds : List (Fin 4)) (A₀ : Tangent n) :
    PathJetBoundAt (fun A=>quaternion (walk (rotate U A) x ds)) A₀ (ds.length:ℝ) :=by
  induction ds generalizing x with
  | nil=>simpa only [walk,quaternion_one,List.length_nil,Nat.cast_zero] using pathJet_one A₀
  | cons μ ds ih=>
    have hh:=pathJet_mul zero_le_one (Nat.cast_nonneg ds.length) (jet_link_at U (x,μ) A₀) (ih (x+step μ))
    simpa only [walk,quaternion_mul,List.length_cons,Nat.cast_add,Nat.cast_one,add_comm] using hh

private lemma jet_axis_at {n : ℕ} (U : Field n) (x : Site 4 n) (μ : Fin 4) (z : ℤ) (A₀ : Tangent n) :
    PathJetBoundAt (fun A=>quaternion (axisTransport (rotate U A) x μ z)) A₀ (z.natAbs:ℝ) :=by
  unfold axisTransport
  split_ifs
  · simpa only [SU2WilsonAveragedLinearization.quaternion_inv_star,List.length_replicate] using
      pathJet_star (jet_walk_at U (x+z • step μ) (List.replicate z.natAbs μ) A₀)
  · simpa only [List.length_replicate] using jet_walk_at U x (List.replicate z.natAbs μ) A₀

lemma jet_integerConnector {n : ℕ} (U : Field n) (x : Site 4 n) (k : Fin 4 → ℤ) (A₀ : Tangent n) :
    PathJetBoundAt (fun A=>quaternion (integerConnector (rotate U A) x k)) A₀ (length k:ℝ) :=by
  have h0:=jet_axis_at U (integerPoint x k 0) 0 (k 0) A₀
  have h1:=jet_axis_at U (integerPoint x k 1) 1 (k 1) A₀
  have h2:=jet_axis_at U (integerPoint x k 2) 2 (k 2) A₀
  have h3:=jet_axis_at U (integerPoint x k 3) 3 (k 3) A₀
  have hh:=pathJet_mul (by positivity) (by positivity)
    (pathJet_mul (by positivity) (by positivity) (pathJet_mul (by positivity) (by positivity) h0 h1) h2) h3
  simpa only [integerConnector,quaternion_mul,length,Nat.cast_sum,Fin.sum_univ_four,Nat.cast_add] using hh

private lemma jet_shortConnector_at {n : ℕ} (U : Field n) (x y : Site 4 n) (A₀ : Tangent n) :
    PathJetBoundAt (fun A=>quaternion (WilsonKineticReference.connector (rotate U A) x y)) A₀
      (connectorLength x y:ℝ) :=by
  have h0:=jet_axis_at U (coordinatePoint x y 0) 0 (y 0-x 0).valMinAbs A₀
  have h1:=jet_axis_at U (coordinatePoint x y 1) 1 (y 1-x 1).valMinAbs A₀
  have h2:=jet_axis_at U (coordinatePoint x y 2) 2 (y 2-x 2).valMinAbs A₀
  have h3:=jet_axis_at U (coordinatePoint x y 3) 3 (y 3-x 3).valMinAbs A₀
  have hh:=pathJet_mul (by positivity) (by positivity)
    (pathJet_mul (by positivity) (by positivity) (pathJet_mul (by positivity) (by positivity) h0 h1) h2) h3
  simpa only [WilsonKineticReference.connector,quaternion_mul,connectorLength,Nat.cast_sum,Fin.sum_univ_four,Nat.cast_add] using hh

private lemma jet_holonomy_at {n : ℕ} (U : Field n) (p : Plaquette 4 n) (A₀ : Tangent n) :
    PathJetBoundAt (fun A=>quaternion (holonomy (fun i=>rotate U A (linkAt p i)))) A₀ 4 :=by
  have h01:=pathJet_mul zero_le_one zero_le_one (jet_link_at U (linkAt p 0) A₀) (jet_link_at U (linkAt p 1) A₀)
  have h012:=pathJet_mul (by norm_num) zero_le_one h01 (pathJet_star (jet_link_at U (linkAt p 2) A₀))
  have hh:=pathJet_mul (by norm_num) zero_le_one h012 (pathJet_star (jet_link_at U (linkAt p 3) A₀))
  simpa only [holonomy,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star,
    show (1:ℝ)+1+1+1=4 by norm_num] using hh

lemma jet_integerBased {n : ℕ} (U : Field n) (p : Plaquette 4 n) (k : Fin 4 → ℤ) (A₀ : Tangent n) :
    PathJetBoundAt (fun A=>quaternion (integerBased (rotate U A) p k)) A₀ (2*(length k:ℝ)+4) :=by
  have hc:=jet_integerConnector U p.1 k A₀
  have hh:=pathJet_mul (by positivity) (by positivity)
    (pathJet_mul (by positivity) (by norm_num : (0:ℝ)≤4) hc (jet_holonomy_at U (p.1+residue n k,p.2) A₀)) (pathJet_star hc)
  have he : (length k:ℝ)+4+(length k:ℝ)=2*(length k:ℝ)+4 :=by ring
  simpa only [integerBased,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star,he] using hh

lemma jet_shortBased {n : ℕ} (U : Field n) (p : Plaquette 4 n) (k : Fin 4 → ℤ) (A₀ : Tangent n) :
    PathJetBoundAt (fun A=>quaternion (shortBased (rotate U A) p k)) A₀
      (2*(connectorLength p.1 (p.1+residue n k):ℝ)+4) :=by
  have hc:=jet_shortConnector_at U p.1 (p.1+residue n k) A₀
  have hh:=pathJet_mul (by positivity) (by positivity)
    (pathJet_mul (by positivity) (by norm_num : (0:ℝ)≤4) hc (jet_holonomy_at U (p.1+residue n k,p.2) A₀)) (pathJet_star hc)
  have he : (connectorLength p.1 (p.1+residue n k):ℝ)+4+(connectorLength p.1 (p.1+residue n k):ℝ)=
      2*(connectorLength p.1 (p.1+residue n k):ℝ)+4 :=by ring
  simpa only [shortBased,basedPlaquette,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star,he] using hh

lemma natAbs_valMinAbs_intCast_le (N : ℕ) [NeZero N] (z : ℤ) :
    (z:ZMod N).valMinAbs.natAbs≤z.natAbs :=by
  by_cases hz : 2*z.natAbs<N
  · exact (Mettapedia.Analysis.PeriodicFourierLocalization.natAbs_valMinAbs_intCast N z hz).le
  · exact (ZMod.natAbs_valMinAbs_le (z:ZMod N)).trans (by omega)

lemma shortLength_le {n : ℕ} (x : Site 4 n) (k : Fin 4 → ℤ) :
    connectorLength x (x+residue n k)≤length k :=by
  unfold connectorLength length
  apply sum_le_sum
  intro i _
  simpa only [Pi.add_apply,add_sub_cancel_left,residue] using natAbs_valMinAbs_intCast_le (n+3) (k i)

lemma norm_chord_deriv_of_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → SU2) (x : E) {L : ℝ} (hL : 0≤L)
    (hf : PathJetBoundAt (fun A=>quaternion (f A)) x L) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (fun A=>WilsonKineticCompletion.chord (f A)) x‖≤2*L^r*Real.exp (L*‖x‖) :=by
  by_cases hr : r=0
  · subst r
    simp only [norm_iteratedFDeriv_zero,pow_zero,mul_one]
    have he : 1≤Real.exp (L*‖x‖) :=Real.one_le_exp_iff.mpr (mul_nonneg hL (norm_nonneg x))
    exact (norm_chord_le_two _).trans (by nlinarith)
  · rw [show (fun A=>WilsonKineticCompletion.chord (f A))=(fun A=>quaternion (f A))-(fun _=>(1:ℍ)) by rfl,
      iteratedFDeriv_sub_apply (hf.1.of_le (by simp)).contDiffAt contDiffAt_const,
      iteratedFDeriv_const_of_ne hr,Pi.zero_apply,sub_zero]
    exact (hf.2 r).trans (by nlinarith [mul_nonneg (pow_nonneg hL r) (Real.exp_pos (L*‖x‖)).le])

theorem integerChord_response {n : ℕ} (U : Field n) (p : Plaquette 4 n) (k : Fin 4 → ℤ)
    (A₀ : Tangent n) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (fun A=>WilsonKineticCompletion.chord (integerBased (rotate U A) p k)) A₀‖≤
      2*(2*(length k:ℝ)+4)^r*Real.exp ((2*(length k:ℝ)+4)*‖A₀‖) :=
  norm_chord_deriv_of_jet _ _ (by positivity) (jet_integerBased U p k A₀) r

theorem shortChord_response {n : ℕ} (U : Field n) (p : Plaquette 4 n) (k : Fin 4 → ℤ)
    (A₀ : Tangent n) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (fun A=>WilsonKineticCompletion.chord (shortBased (rotate U A) p k)) A₀‖≤
      2*(2*(length k:ℝ)+4)^r*Real.exp ((2*(length k:ℝ)+4)*‖A₀‖) :=by
  apply (norm_chord_deriv_of_jet _ _ (by positivity) (jet_shortBased U p k A₀) r).trans
  have hs : (connectorLength p.1 (p.1+residue n k):ℝ)≤(length k:ℝ) :=by exact_mod_cast shortLength_le p.1 k
  gcongr


def rotationRadius : ℝ:=factorDecayRate/128
lemma rotationRadius_pos : 0<rotationRadius :=by unfold rotationRadius;positivity [factorDecayRate_pos]
def integerResponseOrder (r : ℕ) : ℝ:=(r.factorial:ℝ)/rotationRadius^r
lemma integerResponseOrder_pos (r : ℕ) : 0< integerResponseOrder r :=
  div_pos (Nat.cast_pos.mpr r.factorial_pos) (pow_pos rotationRadius_pos r)
def integerResponseBudget (r : ℕ) : ℝ:=2*coefficientBudget*integerResponseOrder r*Real.exp (factorDecayRate/16)

private lemma path_power_le (L : ℝ) (hL : 0≤L) (r : ℕ) :
    L^r≤ integerResponseOrder r*Real.exp (rotationRadius*L) :=by
  have hp:=(div_le_iff₀ (Nat.cast_pos.mpr r.factorial_pos : (0:ℝ)<r.factorial)).mp
    (Real.pow_div_factorial_le_exp (rotationRadius*L) (mul_nonneg rotationRadius_pos.le hL) r)
  rw [mul_pow] at hp
  unfold integerResponseOrder
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos rotationRadius_pos r)).mpr
  nlinarith only [hp]

private lemma path_response_majorant (k : Fin 4 → ℤ) (r : ℕ) {t : ℝ} (ht : t≤rotationRadius) :
    2*(2*(length k:ℝ)+4)^r*Real.exp ((2*(length k:ℝ)+4)*t)≤
      (2*integerResponseOrder r*Real.exp (factorDecayRate/16))*Real.exp ((factorDecayRate/32)*(length k:ℝ)) :=by
  let L : ℝ:=2*(length k:ℝ)+4
  have hL : 0≤L :=by dsimp [L];positivity
  have he : Real.exp (L*t)≤Real.exp (rotationRadius*L) :=Real.exp_le_exp.mpr (by nlinarith)
  have hh:=mul_le_mul (path_power_le L hL r) he (Real.exp_pos _).le
    (mul_nonneg (integerResponseOrder_pos r).le (Real.exp_pos _).le)
  calc
    _=2*(L^r*Real.exp (L*t)) :=by dsimp [L];ring
    _≤2*(integerResponseOrder r*Real.exp (rotationRadius*L)*Real.exp (rotationRadius*L)) :=
      mul_le_mul_of_nonneg_left hh (by norm_num)
    _=(2*integerResponseOrder r)*(Real.exp (rotationRadius*L)*Real.exp (rotationRadius*L)) :=by ring
    _=(2*integerResponseOrder r)*(Real.exp (factorDecayRate/16)*Real.exp ((factorDecayRate/32)*(length k:ℝ))) :=by
      refine congrArg₂ (fun x y : ℝ => x * y) rfl ?_
      rw [←Real.exp_add,←Real.exp_add]
      refine congrArg Real.exp ?_
      dsimp [L]
      unfold rotationRadius
      ring
    _=_ :=by ring

private def termMajorant (j : ℕ) (μ ν : Fin 4) (r : ℕ) (k : Fin 4 → ℤ) : ℝ:=
  (2*integerResponseOrder r*Real.exp (factorDecayRate/16))*
    (Real.exp ((factorDecayRate/32)*(length k:ℝ))*‖factorCoefficient j μ ν k‖)

private lemma summable_coefficient_weighted (j : ℕ) (μ ν : Fin 4) {ζ : ℝ} (hζ : ζ≤factorDecayRate/8) :
    Summable (fun k=>Real.exp (ζ*(length k:ℝ))*‖factorCoefficient j μ ν k‖) :=by
  apply Summable.of_nonneg_of_le (fun k=>by positivity) _ (summable_factorCoefficient_weighted j μ ν)
  intro k
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right hζ (Nat.cast_nonneg _)

private lemma tsum_coefficient_weighted_le (j : ℕ) (μ ν : Fin 4) {ζ : ℝ} (hζ : ζ≤factorDecayRate/8) :
    (∑'k,Real.exp (ζ*(length k:ℝ))*‖factorCoefficient j μ ν k‖)≤coefficientBudget :=by
  apply le_trans _ (tsum_factorCoefficient_weighted_le j μ ν)
  apply Summable.tsum_le_tsum _ (summable_coefficient_weighted j μ ν hζ) (summable_factorCoefficient_weighted j μ ν)
  intro k
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hζ (Nat.cast_nonneg _))

private lemma summable_termMajorant (j : ℕ) (μ ν : Fin 4) (r : ℕ) : Summable (termMajorant j μ ν r) :=
  (summable_coefficient_weighted j μ ν (by linarith [factorDecayRate_pos] : factorDecayRate/32≤factorDecayRate/8)).mul_left _

private lemma tsum_termMajorant_le (j : ℕ) (μ ν : Fin 4) (r : ℕ) :
    (∑'k,termMajorant j μ ν r k)≤ integerResponseBudget r :=by
  unfold termMajorant
  rw [tsum_mul_left]
  have hh:=mul_le_mul_of_nonneg_left (tsum_coefficient_weighted_le j μ ν
    (by linarith [factorDecayRate_pos] : factorDecayRate/32≤factorDecayRate/8))
    (by positivity [integerResponseOrder_pos r] : 0≤2*integerResponseOrder r*Real.exp (factorDecayRate/16))
  simpa only [integerResponseBudget,mul_assoc,mul_comm,mul_left_comm] using hh

private lemma contDiff_integerTerm {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) (k : Fin 4 → ℤ) :
    ContDiff ℝ ∞ (fun A=>realCoefficient j p.2.1.1 p.2.1.2 b k •
      WilsonKineticCompletion.chord (integerBased (rotate U A) p k)) :=
  ((jet_integerBased U p k 0).1.sub contDiff_const).const_smul _ |>.of_le (by simp)

private lemma integerTerm_response_majorant {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n)
    (b : Bool) (r : ℕ) (k : Fin 4 → ℤ) (A : Tangent n) (hA : ‖A‖≤rotationRadius) :
    ‖iteratedFDeriv ℝ r (fun A=>realCoefficient j p.2.1.1 p.2.1.2 b k •
      WilsonKineticCompletion.chord (integerBased (rotate U A) p k)) A‖≤termMajorant j p.2.1.1 p.2.1.2 r k :=by
  have hc : ContDiff ℝ ω (fun A=>WilsonKineticCompletion.chord (integerBased (rotate U A) p k)) :=
    (jet_integerBased U p k A).1.sub contDiff_const
  rw [iteratedFDeriv_const_smul_apply' (hc.of_le (by simp)).contDiffAt,norm_smul,Real.norm_eq_abs]
  have hh:=mul_le_mul (abs_realCoefficient_le j p.2.1.1 p.2.1.2 b k) (integerChord_response U p k A r)
    (norm_nonneg _) (norm_nonneg _)
  apply hh.trans
  have hm:=mul_le_mul_of_nonneg_left (path_response_majorant k r hA)
    (norm_nonneg (factorCoefficient j p.2.1.1 p.2.1.2 k))
  simpa only [termMajorant,mul_assoc,mul_comm,mul_left_comm] using hm

theorem integerRow_contDiffOn {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) :
    ContDiffOn ℝ ∞ (fun A=>integerRow j (rotate U A) p b) (Metric.ball 0 rotationRadius) :=by
  unfold integerRow
  apply Mettapedia.Analysis.LocalSmoothSeries.contDiffOn_tsum (v:=termMajorant j p.2.1.1 p.2.1.2)
    (contDiff_integerTerm j U p b) Metric.isOpen_ball (convex_ball 0 rotationRadius).isPreconnected
    (x₀:=0) (Metric.mem_ball_self rotationRadius_pos) (summable_termMajorant j p.2.1.1 p.2.1.2)
  intro r k A hA
  apply integerTerm_response_majorant j U p b r k A
  exact (by simpa only [Metric.mem_ball,dist_zero_right] using hA : ‖A‖<rotationRadius).le

theorem integerRow_response_sum {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) (r : ℕ) :
    iteratedFDeriv ℝ r (fun A=>integerRow j (rotate U A) p b) 0=
      ∑'k,iteratedFDeriv ℝ r (fun A=>realCoefficient j p.2.1.1 p.2.1.2 b k •
        WilsonKineticCompletion.chord (integerBased (rotate U A) p k)) 0 :=by
  unfold integerRow
  apply Mettapedia.Analysis.LocalSmoothSeries.iteratedFDeriv_tsum_on r (v:=termMajorant j p.2.1.1 p.2.1.2)
    (contDiff_integerTerm j U p b) Metric.isOpen_ball (convex_ball 0 rotationRadius).isPreconnected
    (x₀:=0) (Metric.mem_ball_self rotationRadius_pos) (summable_termMajorant j p.2.1.1 p.2.1.2) _
    (Metric.mem_ball_self rotationRadius_pos)
  intro m k A hA
  exact integerTerm_response_majorant j U p b m k A
    ((by simpa only [Metric.mem_ball,dist_zero_right] using hA : ‖A‖<rotationRadius).le)

theorem integerRow_response {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (fun A=>integerRow j (rotate U A) p b) 0‖≤ integerResponseBudget r :=by
  rw [integerRow_response_sum]
  have hb (k : Fin 4 → ℤ) :=integerTerm_response_majorant j U p b r k 0
    (by simpa only [norm_zero] using rotationRadius_pos.le)
  have hs :=Summable.of_nonneg_of_le (fun k=>norm_nonneg _) hb (summable_termMajorant j p.2.1.1 p.2.1.2 r)
  exact (norm_tsum_le_tsum_norm hs).trans
    ((Summable.tsum_le_tsum hb hs (summable_termMajorant j p.2.1.1 p.2.1.2 r)).trans (tsum_termMajorant_le j p.2.1.1 p.2.1.2 r))

/-- Termwise first response, retaining convergence before evaluation on a
specified physical tangent. -/
theorem integerRow_fderiv_hasSum {n : ℕ} (j : ℕ) (U : Field n)
    (p : Plaquette 4 n) (b : Bool) (A : Tangent n) :
    HasSum (fun k =>
      fderiv ℝ (fun X => realCoefficient j p.2.1.1 p.2.1.2 b k •
        WilsonKineticCompletion.chord (integerBased (rotate U X) p k)) 0 A)
      (fderiv ℝ (fun X => integerRow j (rotate U X) p b) 0 A) := by
  have hD : HasFDerivAt (fun X => integerRow j (rotate U X) p b)
      (∑' k, fderiv ℝ (fun X => realCoefficient j p.2.1.1 p.2.1.2 b k •
        WilsonKineticCompletion.chord (integerBased (rotate U X) p k)) 0) 0 := by
    unfold integerRow
    apply Mettapedia.Analysis.LocalSmoothSeries.hasFDerivAt_tsum_on
      (v := termMajorant j p.2.1.1 p.2.1.2) (contDiff_integerTerm j U p b)
      Metric.isOpen_ball (convex_ball 0 rotationRadius).isPreconnected
      (x₀ := 0) (Metric.mem_ball_self rotationRadius_pos)
      (summable_termMajorant j p.2.1.1 p.2.1.2) _
      (Metric.mem_ball_self rotationRadius_pos)
    intro r k X hX
    exact integerTerm_response_majorant j U p b r k X
      ((by simpa only [Metric.mem_ball, dist_zero_right] using hX : ‖X‖ < rotationRadius).le)
  have hb (k : Fin 4 → ℤ) := integerTerm_response_majorant j U p b 1 k 0
    (by simpa only [norm_zero] using rotationRadius_pos.le)
  simp only [norm_iteratedFDeriv_one] at hb
  have hs := Summable.of_norm_bounded (summable_termMajorant j p.2.1.1 p.2.1.2 1) hb
  rw [hD.fderiv]
  exact hs.hasSum.mapL (ContinuousLinearMap.apply ℝ ℍ A)


private lemma contDiff_shortTerm {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) (k : Fin 4 → ℤ) :
    ContDiff ℝ ∞ (fun A=>realCoefficient j p.2.1.1 p.2.1.2 b k •
      WilsonKineticCompletion.chord (shortBased (rotate U A) p k)) :=
  ((jet_shortBased U p k 0).1.sub contDiff_const).const_smul _ |>.of_le (by simp)

private lemma shortTerm_response_majorant {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n)
    (b : Bool) (r : ℕ) (k : Fin 4 → ℤ) (A : Tangent n) (hA : ‖A‖≤rotationRadius) :
    ‖iteratedFDeriv ℝ r (fun A=>realCoefficient j p.2.1.1 p.2.1.2 b k •
      WilsonKineticCompletion.chord (shortBased (rotate U A) p k)) A‖≤termMajorant j p.2.1.1 p.2.1.2 r k :=by
  have hc : ContDiff ℝ ω (fun A=>WilsonKineticCompletion.chord (shortBased (rotate U A) p k)) :=
    (jet_shortBased U p k A).1.sub contDiff_const
  rw [iteratedFDeriv_const_smul_apply' (hc.of_le (by simp)).contDiffAt,norm_smul,Real.norm_eq_abs]
  have hh:=mul_le_mul (abs_realCoefficient_le j p.2.1.1 p.2.1.2 b k) (shortChord_response U p k A r)
    (norm_nonneg _) (norm_nonneg _)
  apply hh.trans
  have hm:=mul_le_mul_of_nonneg_left (path_response_majorant k r hA)
    (norm_nonneg (factorCoefficient j p.2.1.1 p.2.1.2 k))
  simpa only [termMajorant,mul_assoc,mul_comm,mul_left_comm] using hm

theorem shortRow_response_sum {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) (r : ℕ) :
    iteratedFDeriv ℝ r (fun A=>row j (rotate U A) p b) 0=
      ∑'k,iteratedFDeriv ℝ r (fun A=>realCoefficient j p.2.1.1 p.2.1.2 b k •
        WilsonKineticCompletion.chord (shortBased (rotate U A) p k)) 0 :=by
  have he : (fun A=>row j (rotate U A) p b)=(fun A=>∑'k,realCoefficient j p.2.1.1 p.2.1.2 b k •
      WilsonKineticCompletion.chord (shortBased (rotate U A) p k)) :=by
    funext A
    exact (hasSum_shortRow j (rotate U A) p b).tsum_eq.symm
  rw [he]
  apply Mettapedia.Analysis.LocalSmoothSeries.iteratedFDeriv_tsum_on r (v:=termMajorant j p.2.1.1 p.2.1.2)
    (contDiff_shortTerm j U p b) Metric.isOpen_ball (convex_ball 0 rotationRadius).isPreconnected
    (x₀:=0) (Metric.mem_ball_self rotationRadius_pos) (summable_termMajorant j p.2.1.1 p.2.1.2) _
    (Metric.mem_ball_self rotationRadius_pos)
  intro m k A hA
  exact shortTerm_response_majorant j U p b m k A
    ((by simpa only [Metric.mem_ball,dist_zero_right] using hA : ‖A‖<rotationRadius).le)

theorem shortRow_response_le {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (fun A=>row j (rotate U A) p b) 0‖≤ integerResponseBudget r :=by
  rw [shortRow_response_sum]
  have hb (k : Fin 4 → ℤ) :=shortTerm_response_majorant j U p b r k 0
    (by simpa only [norm_zero] using rotationRadius_pos.le)
  have hs :=Summable.of_nonneg_of_le (fun k=>norm_nonneg _) hb (summable_termMajorant j p.2.1.1 p.2.1.2 r)
  exact (norm_tsum_le_tsum_norm hs).trans
    ((Summable.tsum_le_tsum hb hs (summable_termMajorant j p.2.1.1 p.2.1.2 r)).trans (tsum_termMajorant_le j p.2.1.1 p.2.1.2 r))

private lemma contDiff_windingTerm {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) (k : Fin 4 → ℤ) :
    ContDiff ℝ ∞ (fun A=>windingTerm j (rotate U A) p b k) :=by
  unfold windingTerm
  exact (((jet_integerBased U p k 0).1.sub contDiff_const).sub
    ((jet_shortBased U p k 0).1.sub contDiff_const)).const_smul _ |>.of_le (by simp)

private lemma windingTerm_response_majorant {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n)
    (b : Bool) (r : ℕ) (k : Fin 4 → ℤ) (A : Tangent n) (hA : ‖A‖≤rotationRadius) :
    ‖iteratedFDeriv ℝ r (fun A=>windingTerm j (rotate U A) p b k) A‖≤2*termMajorant j p.2.1.1 p.2.1.2 r k :=by
  have he : (fun A=>windingTerm j (rotate U A) p b k)=
      (fun A=>realCoefficient j p.2.1.1 p.2.1.2 b k • WilsonKineticCompletion.chord (integerBased (rotate U A) p k))-
      (fun A=>realCoefficient j p.2.1.1 p.2.1.2 b k • WilsonKineticCompletion.chord (shortBased (rotate U A) p k)) :=by
    funext A;simp only [windingTerm,smul_sub,Pi.sub_apply]
  rw [he,iteratedFDeriv_sub_apply ((contDiff_integerTerm j U p b k).of_le (by simp)).contDiffAt
    ((contDiff_shortTerm j U p b k).of_le (by simp)).contDiffAt]
  have h1 :=integerTerm_response_majorant j U p b r k A hA
  have h2 :=shortTerm_response_majorant j U p b r k A hA
  exact (norm_sub_le _ _).trans (by linarith only [h1,h2])

theorem windingRow_contDiffOn {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) :
    ContDiffOn ℝ ∞ (fun A=>windingRow j (rotate U A) p b) (Metric.ball 0 rotationRadius) :=by
  unfold windingRow
  apply Mettapedia.Analysis.LocalSmoothSeries.contDiffOn_tsum (v:=fun r k=>2*termMajorant j p.2.1.1 p.2.1.2 r k)
    (contDiff_windingTerm j U p b) Metric.isOpen_ball (convex_ball 0 rotationRadius).isPreconnected
    (x₀:=0) (Metric.mem_ball_self rotationRadius_pos) (fun r=>(summable_termMajorant j p.2.1.1 p.2.1.2 r).mul_left 2)
  intro r k A hA
  exact windingTerm_response_majorant j U p b r k A
    ((by simpa only [Metric.mem_ball,dist_zero_right] using hA : ‖A‖<rotationRadius).le)

theorem windingRow_response_sum {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) (r : ℕ) :
    iteratedFDeriv ℝ r (fun A=>windingRow j (rotate U A) p b) 0=
      ∑'k,iteratedFDeriv ℝ r (fun A=>windingTerm j (rotate U A) p b k) 0 :=by
  unfold windingRow
  apply Mettapedia.Analysis.LocalSmoothSeries.iteratedFDeriv_tsum_on r (v:=fun r k=>2*termMajorant j p.2.1.1 p.2.1.2 r k)
    (contDiff_windingTerm j U p b) Metric.isOpen_ball (convex_ball 0 rotationRadius).isPreconnected
    (x₀:=0) (Metric.mem_ball_self rotationRadius_pos) (fun r=>(summable_termMajorant j p.2.1.1 p.2.1.2 r).mul_left 2) _
    (Metric.mem_ball_self rotationRadius_pos)
  intro m k A hA
  exact windingTerm_response_majorant j U p b m k A
    ((by simpa only [Metric.mem_ball,dist_zero_right] using hA : ‖A‖<rotationRadius).le)

def windingResponseBudget (r : ℕ) : ℝ:=4*coefficientBudget*integerResponseOrder r*Real.exp (factorDecayRate/16)

private lemma weighted_windingTerm_le_tail {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n)
    (b : Bool) (r : ℕ) (k : Fin 4 → ℤ) :
    Real.exp ((factorDecayRate/32)*(length k:ℝ))*
      ‖iteratedFDeriv ℝ r (fun A=>windingTerm j (rotate U A) p b k) 0‖≤
      (4*integerResponseOrder r*Real.exp (factorDecayRate/16))*
        tail (factorCoefficient j p.2.1.1 p.2.1.2) (factorDecayRate/16) ((n+3)/2) k :=by
  unfold tail
  split_ifs with hk
  · have hh:=windingTerm_response_majorant j U p b r k 0 (by simpa only [norm_zero] using rotationRadius_pos.le)
    have hm:=mul_le_mul_of_nonneg_left hh (Real.exp_pos ((factorDecayRate/32)*(length k:ℝ))).le
    apply hm.trans_eq
    unfold termMajorant
    calc
      _=(4*integerResponseOrder r*Real.exp (factorDecayRate/16))*
        ((Real.exp ((factorDecayRate/32)*(length k:ℝ))*Real.exp ((factorDecayRate/32)*(length k:ℝ)))*
          ‖factorCoefficient j p.2.1.1 p.2.1.2 k‖) :=by ring
      _=_ :=by rw [←Real.exp_add,show (factorDecayRate/32)*(length k:ℝ)+(factorDecayRate/32)*(length k:ℝ)=
        (factorDecayRate/16)*(length k:ℝ) by ring]
  · have he : (fun A : Tangent n=>windingTerm j (rotate U A) p b k)=(fun _=>0) :=by
      funext A;exact windingTerm_zero_of_length j (rotate U A) p b k (by omega)
    rw [he]
    cases r with
    | zero=>simp
    | succ r=>simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r)]

theorem weighted_windingTerm_response {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) (r : ℕ) :
    (∑'k,Real.exp ((factorDecayRate/32)*(length k:ℝ))*
      ‖iteratedFDeriv ℝ r (fun A=>windingTerm j (rotate U A) p b k) 0‖)≤
      windingResponseBudget r*Real.exp (-(factorDecayRate/16)*(((n+3)/2:ℕ):ℝ)) :=by
  have hc : 0≤4*integerResponseOrder r*Real.exp (factorDecayRate/16) :=by positivity [integerResponseOrder_pos r]
  have hs :=(summable_factorCoefficient_tail j p.2.1.1 p.2.1.2 ((n+3)/2)).mul_left
    (4*integerResponseOrder r*Real.exp (factorDecayRate/16))
  have hb:=weighted_windingTerm_le_tail j U p b r
  have hn:=Summable.of_nonneg_of_le (fun k=>by positivity) hb hs
  calc
    _≤∑'k,(4*integerResponseOrder r*Real.exp (factorDecayRate/16))*
        tail (factorCoefficient j p.2.1.1 p.2.1.2) (factorDecayRate/16) ((n+3)/2) k :=
      Summable.tsum_le_tsum hb hn hs
    _≤windingResponseBudget r*Real.exp (-(factorDecayRate/16)*(((n+3)/2:ℕ):ℝ)) :=by
      rw [tsum_mul_left]
      have hh:=mul_le_mul_of_nonneg_left (tsum_factorCoefficient_tail_le j p.2.1.1 p.2.1.2 ((n+3)/2)) hc
      simpa only [windingResponseBudget,mul_assoc,mul_comm,mul_left_comm] using hh

theorem windingRow_response {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (fun A=>windingRow j (rotate U A) p b) 0‖≤
      windingResponseBudget r*Real.exp (-(factorDecayRate/16)*(((n+3)/2:ℕ):ℝ)) :=by
  rw [windingRow_response_sum]
  have hb (k : Fin 4 → ℤ) :=windingTerm_response_majorant j U p b r k 0
    (by simpa only [norm_zero] using rotationRadius_pos.le)
  have hs:=Summable.of_nonneg_of_le (fun k=>norm_nonneg _) hb ((summable_termMajorant j p.2.1.1 p.2.1.2 r).mul_left 2)
  have hnorm (k : Fin 4 → ℤ) :
      ‖iteratedFDeriv ℝ r (fun A=>windingTerm j (rotate U A) p b k) 0‖≤
        Real.exp ((factorDecayRate/32)*(length k:ℝ))*‖iteratedFDeriv ℝ r (fun A=>windingTerm j (rotate U A) p b k) 0‖ :=by
    have he : 1≤Real.exp ((factorDecayRate/32)*(length k:ℝ)) :=Real.one_le_exp_iff.mpr (by positivity [factorDecayRate_pos])
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he (norm_nonneg _)
  have htail:=weighted_windingTerm_le_tail j U p b r
  have hweighted:=Summable.of_nonneg_of_le (fun k=>by positivity) htail
    ((summable_factorCoefficient_tail j p.2.1.1 p.2.1.2 ((n+3)/2)).mul_left (4*integerResponseOrder r*Real.exp (factorDecayRate/16)))
  exact (norm_tsum_le_tsum_norm hs).trans ((Summable.tsum_le_tsum hnorm hs hweighted).trans
    (weighted_windingTerm_response j U p b r))


private lemma response_contDiffAt {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Tangent n → F} (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 rotationRadius)) : ContDiffAt ℝ ∞ f 0 :=
  (hf 0 (Metric.mem_ball_self rotationRadius_pos)).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self rotationRadius_pos))

def bilinearResponseBudget (A B : ℕ → ℝ) (r : ℕ) : ℝ:=
  ∑i∈range (r+1),(r.choose i:ℝ)*A i*B (r-i)

def holonomyResponseBudget (r : ℕ) : ℝ:=
  2*bilinearResponseBudget integerResponseBudget windingResponseBudget r+
    bilinearResponseBudget windingResponseBudget windingResponseBudget r

private lemma inner_response_bound {n : ℕ} {f g : Tangent n → ℍ} {A B : ℕ → ℝ} {D : ℝ}
    (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 rotationRadius))
    (hg : ContDiffOn ℝ ∞ g (Metric.ball 0 rotationRadius))
    (hA : ∀i,0≤A i) (hb : ∀i,‖iteratedFDeriv ℝ i f 0‖≤A i)
    (hc : ∀i,‖iteratedFDeriv ℝ i g 0‖≤B i*D) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (fun x=>⟪f x,g x⟫_ℝ) 0‖≤bilinearResponseBudget A B r*D :=by
  have hx : (0:Tangent n)∈Metric.ball 0 rotationRadius:=Metric.mem_ball_self rotationRadius_pos
  have hh:=(innerSL ℝ (E:=ℍ)).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one hf hg
    Metric.isOpen_ball.uniqueDiffOn hx (by simp : (r:ℕ∞ω)≤∞) (norm_innerSL_le ℝ)
  have hw (i : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : Tangent n → F) :
      iteratedFDerivWithin ℝ i h (Metric.ball 0 rotationRadius) 0=iteratedFDeriv ℝ i h 0 :=
    iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball hx
  simp only [hw] at hh
  apply hh.trans
  unfold bilinearResponseBudget
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  have h1:=mul_le_mul_of_nonneg_left (hb i) (by positivity : (0:ℝ)≤r.choose i)
  have h2:=mul_le_mul h1 (hc (r-i)) (norm_nonneg _) (mul_nonneg (by positivity) (hA i))
  simpa only [mul_assoc] using h2

private lemma norm_add_derivative_le {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Tangent n → F} (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (fun x=>f x+g x) 0‖≤‖iteratedFDeriv ℝ r f 0‖+‖iteratedFDeriv ℝ r g 0‖ :=by
  rw [fun_iteratedFDeriv_add_apply (hf.of_le (by simp)) (hg.of_le (by simp))]
  exact norm_add_le _ _

theorem kineticHolonomyTerm_response {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (fun A=>kineticHolonomyTerm j (rotate U A) p) 0‖≤
      holonomyResponseBudget r*Real.exp (-(factorDecayRate/16)*(((n+3)/2:ℕ):ℝ)) :=by
  let D : ℝ:=Real.exp (-(factorDecayRate/16)*(((n+3)/2:ℕ):ℝ))
  have hD : D≤1 :=Real.exp_le_one_iff.mpr (by
    have hh:=mul_nonneg (by positivity [factorDecayRate_pos] : (0:ℝ)≤factorDecayRate/16)
      (Nat.cast_nonneg ((n+3)/2) : (0:ℝ)≤((n+3)/2:ℕ))
    nlinarith only [hh])
  have hr (i : ℕ) : 0≤ integerResponseBudget i :=by unfold integerResponseBudget;positivity [coefficientBudget_pos,integerResponseOrder_pos i]
  have hw (i : ℕ) : 0≤windingResponseBudget i :=by unfold windingResponseBudget;positivity [coefficientBudget_pos,integerResponseOrder_pos i]
  have hrow (b : Bool) : ContDiffOn ℝ ∞ (fun A=>row j (rotate U A) p b) (Metric.ball 0 rotationRadius) :=
    (contDiff_row_rotation j U p b).contDiffOn.of_le (by simp)
  have hwind (b : Bool) :=windingRow_contDiffOn j U p b
  have hb (b : Bool) (i : ℕ) : ‖iteratedFDeriv ℝ i (fun A=>windingRow j (rotate U A) p b) 0‖≤windingResponseBudget i :=
    (windingRow_response j U p b i).trans (mul_le_of_le_one_right (hw i) hD)
  have hpair (b : Bool) :=inner_response_bound (A:=integerResponseBudget) (B:=windingResponseBudget) (D:=D) (hrow b) (hwind b) hr
    (shortRow_response_le j U p b) (windingRow_response j U p b) r
  have hsquare (b : Bool) :=inner_response_bound (A:=windingResponseBudget) (B:=windingResponseBudget) (D:=D) (hwind b) (hwind b) hw
    (hb b) (windingRow_response j U p b) r
  have he : (fun A=>kineticHolonomyTerm j (rotate U A) p)=
      (fun A=>⟪row j (rotate U A) p false,windingRow j (rotate U A) p false⟫_ℝ+
        ⟪row j (rotate U A) p true,windingRow j (rotate U A) p true⟫_ℝ)+
      (fun A=>(1/2:ℝ) • (⟪windingRow j (rotate U A) p false,windingRow j (rotate U A) p false⟫_ℝ+
        ⟪windingRow j (rotate U A) p true,windingRow j (rotate U A) p true⟫_ℝ)) :=by
    funext A
    simp only [Pi.add_apply,smul_eq_mul,real_inner_self_eq_norm_sq,kineticHolonomyTerm_gram]
  have hpf :=(hrow false).inner ℝ (hwind false)
  have hpt :=(hrow true).inner ℝ (hwind true)
  have hsf :=(hwind false).inner ℝ (hwind false)
  have hst :=(hwind true).inner ℝ (hwind true)
  have hpn:=norm_add_derivative_le (response_contDiffAt hpf) (response_contDiffAt hpt) r
  have hsn:=norm_add_derivative_le (response_contDiffAt hsf) (response_contDiffAt hst) r
  rw [he]
  have hsum:=norm_add_derivative_le (response_contDiffAt (hpf.add hpt))
    (response_contDiffAt ((hsf.add hst).const_smul (1/2:ℝ))) r
  apply hsum.trans
  rw [iteratedFDeriv_const_smul_apply' ((response_contDiffAt (hsf.add hst)).of_le (by simp)),norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  unfold holonomyResponseBudget
  dsimp [D] at *
  nlinarith only [hpair false,hpair true,hsquare false,hsquare true,hpn,hsn]


theorem integerRow_flat {n : ℕ} (j : ℕ) (U : Field n)
    (hU : ∀p : Plaquette 4 n,holonomy (fun i=>U (linkAt p i))=1) (p : Plaquette 4 n) (b : Bool) :
    integerRow j U p b=0 :=by
  simp [integerRow,integerBased,hU,WilsonKineticCompletion.chord]

theorem shortRow_flat {n : ℕ} (j : ℕ) (U : Field n)
    (hU : ∀p : Plaquette 4 n,holonomy (fun i=>U (linkAt p i))=1) (p : Plaquette 4 n) (b : Bool) :
    row j U p b=0 :=by
  simp [row,basedPlaquette,hU,WilsonKineticCompletion.chord]

theorem windingRow_flat {n : ℕ} (j : ℕ) (U : Field n)
    (hU : ∀p : Plaquette 4 n,holonomy (fun i=>U (linkAt p i))=1) (p : Plaquette 4 n) (b : Bool) :
    windingRow j U p b=0 :=by
  rw [windingRow_eq,integerRow_flat j U hU,shortRow_flat j U hU,sub_self]

theorem kineticHolonomyTerm_flat {n : ℕ} (j : ℕ) (U : Field n)
    (hU : ∀p : Plaquette 4 n,holonomy (fun i=>U (linkAt p i))=1) (p : Plaquette 4 n) :
    kineticHolonomyTerm j U p=0 :=by
  simp only [kineticHolonomyTerm_gram,shortRow_flat j U hU,windingRow_flat j U hU,
    inner_zero_left,norm_zero,zero_pow (by decide : 2≠0),zero_add,mul_zero]

theorem kineticHolonomyTerm_hasFDerivAt_flat {n : ℕ} (j : ℕ) (U : Field n)
    (hU : ∀p : Plaquette 4 n,holonomy (fun i=>U (linkAt p i))=1) (p : Plaquette 4 n) :
    HasFDerivAt (𝕜:=ℝ) (fun A=>kineticHolonomyTerm j (rotate U A) p) 0 0 :=by
  have hr (b : Bool) : DifferentiableAt ℝ (fun A=>row j (rotate U A) p b) 0 :=
    (contDiff_row_rotation j U p b).differentiable (by simp) 0
  have hw (b : Bool) : DifferentiableAt ℝ (fun A=>windingRow j (rotate U A) p b) 0 :=
    (response_contDiffAt (windingRow_contDiffOn j U p b)).differentiableAt (by simp)
  have hzero : fderivInnerCLM ℝ ((0:ℍ),0)=0 :=by
    apply ContinuousLinearMap.ext
    intro v
    simp [fderivInnerCLM_apply]
  have hp (b : Bool) : HasFDerivAt (𝕜:=ℝ) (fun A=>⟪row j (rotate U A) p b,windingRow j (rotate U A) p b⟫_ℝ) 0 0 :=by
    have hh:=(hr b).hasFDerivAt.inner ℝ (hw b).hasFDerivAt
    simpa only [rotate_zero,shortRow_flat j U hU,windingRow_flat j U hU,hzero,
      ContinuousLinearMap.zero_comp] using hh
  have hn (b : Bool) : HasFDerivAt (𝕜:=ℝ) (fun A=>‖windingRow j (rotate U A) p b‖^2) 0 0 :=by
    have hh:=(hw b).hasFDerivAt.norm_sq
    simpa only [rotate_zero,windingRow_flat j U hU,map_zero,ContinuousLinearMap.zero_comp,smul_zero] using hh
  have hh:=((hp false).add (hp true)).add (((hn false).add (hn true)).const_smul (1/2:ℝ))
  simp only [zero_add,smul_zero] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [] with A
  simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] using kineticHolonomyTerm_gram j (rotate U A) p

theorem kineticHolonomyTerm_fderiv_flat {n : ℕ} (j : ℕ) (U : Field n)
    (hU : ∀p : Plaquette 4 n,holonomy (fun i=>U (linkAt p i))=1) (p : Plaquette 4 n) :
    fderiv ℝ (fun A=>kineticHolonomyTerm j (rotate U A) p) 0=0 :=
  (kineticHolonomyTerm_hasFDerivAt_flat j U hU p).fderiv

end Mettapedia.QuantumTheory.YangMills.WilsonKineticWinding

namespace Mettapedia.QuantumTheory.YangMills.WilsonKineticWinding
open StrongCouplingCrossing SU2WilsonAveragedBlock WilsonKineticResponse WilsonKineticReference

lemma choose_mul_integerResponseOrder {r i : ℕ} (hi : i≤r) :
    (r.choose i:ℝ)*integerResponseOrder i*integerResponseOrder (r-i)=integerResponseOrder r :=by
  have hp : rotationRadius^i*rotationRadius^(r-i)=rotationRadius^r :=by
    rw [←pow_add,Nat.add_sub_of_le hi]
  have hf : (r.choose i:ℝ)*(i.factorial:ℝ)*((r-i).factorial:ℝ)=(r.factorial:ℝ) :=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  unfold integerResponseOrder
  calc
    _=((r.choose i:ℝ)*(i.factorial:ℝ)*((r-i).factorial:ℝ))/(rotationRadius^i*rotationRadius^(r-i)) :=by
      simp only [div_eq_mul_inv,mul_inv];ring
    _=_ :=by rw [hp,hf]

lemma bilinearResponseBudget_scaled_order (a b : ℝ) (r : ℕ) :
    bilinearResponseBudget (fun i=>a*integerResponseOrder i) (fun i=>b*integerResponseOrder i) r=
      a*b*(r+1:ℝ)*integerResponseOrder r :=by
  unfold bilinearResponseBudget
  calc
    _=∑i∈range (r+1),a*b*integerResponseOrder r :=by
      apply sum_congr rfl
      intro i hi
      have h:=choose_mul_integerResponseOrder (r:=r) (i:=i) (Nat.le_of_lt_succ (mem_range.mp hi))
      calc
        _=a*b*((r.choose i:ℝ)*integerResponseOrder i*integerResponseOrder (r-i)) :=by ring
        _=_ :=by rw [h]
    _=_ :=by simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one];ring

theorem holonomyResponseBudget_eq (r : ℕ) :
    holonomyResponseBudget r=32*coefficientBudget^2*Real.exp (factorDecayRate/8)*
      ((r+1).factorial:ℝ)/rotationRadius^r :=by
  have hA : integerResponseBudget=(fun i=>(2*coefficientBudget*Real.exp (factorDecayRate/16))*integerResponseOrder i) :=by
    funext i;unfold integerResponseBudget;ring
  have hB : windingResponseBudget=(fun i=>(4*coefficientBudget*Real.exp (factorDecayRate/16))*integerResponseOrder i) :=by
    funext i;unfold windingResponseBudget;ring
  unfold holonomyResponseBudget
  rw [hA,hB,bilinearResponseBudget_scaled_order,bilinearResponseBudget_scaled_order]
  simp only [integerResponseOrder,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [show Real.exp (factorDecayRate/8)=Real.exp (factorDecayRate/16)*Real.exp (factorDecayRate/16) from by
    rw [←Real.exp_add];congr 1;ring]
  ring

lemma windingTail_le_exp (n : ℕ) :
    Real.exp (-(factorDecayRate/16)*(((n+3)/2:ℕ):ℝ))≤
      Real.exp (factorDecayRate/32)*Real.exp (-(factorDecayRate/32)*(n+3:ℝ)) :=by
  have hn : n+3≤2*((n+3)/2)+1 :=by omega
  have hn' : (n+3:ℝ)≤2*(((n+3)/2:ℕ):ℝ)+1 :=by exact_mod_cast hn
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left hn' factorDecayRate_pos.le]

theorem kineticHolonomyTerm_response_exp {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (fun A=>kineticHolonomyTerm j (rotate U A) p) 0‖≤
      (32*coefficientBudget^2*Real.exp (5*factorDecayRate/32)*((r+1).factorial:ℝ)/rotationRadius^r)*
        Real.exp (-(factorDecayRate/32)*(n+3:ℝ)) :=by
  have hc : 0≤holonomyResponseBudget r :=by rw [holonomyResponseBudget_eq];positivity [rotationRadius_pos]
  apply ((kineticHolonomyTerm_response j U p r).trans
    (mul_le_mul_of_nonneg_left (windingTail_le_exp n) hc)).trans_eq
  rw [holonomyResponseBudget_eq]
  calc
    _=(32*coefficientBudget^2*((r+1).factorial:ℝ)/rotationRadius^r)*
      (Real.exp (factorDecayRate/8)*Real.exp (factorDecayRate/32))*Real.exp (-(factorDecayRate/32)*(n+3:ℝ)) :=by ring
    _=_ :=by rw [←Real.exp_add,show factorDecayRate/8+factorDecayRate/32=5*factorDecayRate/32 by ring];ring

end Mettapedia.QuantumTheory.YangMills.WilsonKineticWinding
