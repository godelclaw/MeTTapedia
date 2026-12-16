import Mettapedia.QuantumTheory.YangMills.WilsonRepeatedExtraction

/-!
# Analytic dependence of the measured Taylor coefficients on the first change

A plaquette is pinned on a single link. Its exact kernel ratio is
exponential in a scalar and a transverse quaternion coordinate.
Conjugacy permits averaging the two signs of the transverse component.
The even series in its square is analytic across zero, including after
integration. This gives a joint extension in the tilt and radial energy
and removes the square root from the right Taylor coefficients.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Filter Real
open scoped Classical Topology Quaternion
namespace Mettapedia.QuantumTheory.YangMills.WilsonRepeatedExtraction

open CompactTransferGap.IntegralKernel (integralMap integralMap_apply)
open WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonAveragedBlock
open SU2WilsonCoordinates SU2WilsonAveragedKernel SU2WilsonAveragedPaths
open WilsonHolonomyMarginal
open StrongCouplingCrossing (Plaquette linkAt)

namespace Radial
open FormalMultilinearSeries
section Series

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

def evenCoeff (k : ℕ) : ℝ := ((2*k).factorial : ℝ)⁻¹

private lemma entire : (ofScalars C(X,ℝ) evenCoeff).radius = ⊤ := by
  apply ofScalars_radius_eq_top_of_tendsto
  · exact Eventually.of_forall fun k => by unfold evenCoeff; positivity
  have h : Tendsto (fun k : ℕ => 2 * (k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  refine ((tendsto_atTop_add_const_right atTop (1:ℝ) h).atTop_mul_atTop₀
    (tendsto_atTop_add_const_right atTop (2:ℝ) h)).inv_tendsto_atTop.congr
    fun k => ?_
  simp only [Pi.inv_apply,evenCoeff,Real.norm_eq_abs,abs_inv, Nat.abs_cast,
    show 2*k.succ = (2*k+1)+1 by omega,Nat.factorial_succ]
  push_cast
  field_simp
  ring

def evenSeries (A : C(X,ℝ)) := ofScalarsSum evenCoeff A

theorem analytic_even (A : C(X,ℝ)) : AnalyticAt ℝ evenSeries A :=
  FormalMultilinearSeries.analyticOnNhd (p:=ofScalars C(X,ℝ) evenCoeff) A (by
    rw [entire]; exact edist_lt_top _ _)

theorem eval_even (A : C(X,ℝ)) (x : X) (u : ℝ) (hu : A x = u^2) :
    evenSeries A x = Real.cosh u := by
  have h := (ofScalars C(X,ℝ) evenCoeff).hasSum (x:=A) (by rw [entire]; exact edist_lt_top _ _)
  simp_rw [ofScalars_apply_eq] at h
  have hh := h.mapL (ContinuousMap.evalCLM ℝ x)
  change HasSum (fun n => (evenCoeff n • A^n) x) (evenSeries A x) at hh
  simp only [ContinuousMap.smul_apply,ContinuousMap.pow_apply,hu,evenCoeff,smul_eq_mul] at hh
  apply hh.unique
  simpa only [pow_mul,div_eq_inv_mul] using Real.hasSum_cosh u

theorem eval_exp (A : C(X,ℝ)) (x : X) :
    NormedSpace.exp A x = Real.exp (A x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ x)
    (ContinuousMap.evalCLM ℝ x).continuous A

variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def massExtension (β : ℝ) (H D P Q : C(X,ℝ)) (a : ℝ × ℝ) :=
  integralMap μ (H * NormedSpace.exp (a.1 • D - (a.2/β) • P) *
    evenSeries ((1-(1-a.2/β)^2) • Q^2))

theorem analytic_massExtension (β : ℝ) (H D P Q : C(X,ℝ)) (a : ℝ × ℝ) :
    AnalyticAt ℝ (massExtension μ β H D P Q) a := by
  have h : AnalyticAt ℝ (fun x : ℝ × ℝ => x.2/β) a := by
    simp only [div_eq_mul_inv]
    exact analyticAt_snd.mul analyticAt_const
  have e : AnalyticAt ℝ (fun x : ℝ × ℝ => x.1 • D - (x.2/β) • P) a :=
    (analyticAt_fst.smul analyticAt_const).sub (h.smul analyticAt_const)
  have he : AnalyticAt ℝ (fun x : ℝ × ℝ => (1-(1-x.2/β)^2) • Q^2) a :=
    (analyticAt_const.sub ((analyticAt_const.sub h).pow 2)).smul analyticAt_const
  exact ((integralMap μ).analyticAt _).comp
    ((analyticAt_const.mul ((NormedSpace.exp_analytic _).comp e)).mul
      ((analytic_even _).comp he))

theorem eval_massExtension (β : ℝ) (H D P Q : C(X,ℝ)) (z x u : ℝ)
    (hu : 1 - (1-x/β)^2 = u^2) :
    massExtension μ β H D P Q (z,x) =
      ∫ p, H p * Real.exp (z*D p - x/β*P p) * Real.cosh (u*Q p) ∂μ := by
  rw [massExtension,integralMap_apply]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [ContinuousMap.mul_apply,eval_exp,ContinuousMap.sub_apply,
    ContinuousMap.smul_apply,smul_eq_mul]
  rw [eval_even _ _ (u*Q p) (by simp [mul_pow,hu])]

end Series

section Germ

variable (f : ℝ × ℝ → ℝ)
private lemma analytic_sections (k : ℕ) {a : ℝ × ℝ} (hf : AnalyticAt ℝ f a) :
    AnalyticAt ℝ (fun b : ℝ × ℝ => iteratedDeriv k (fun x => f (b.1,x)) b.2) a := by
  induction k with
  | zero => simpa
  | succ k ih =>
    let F (b : ℝ × ℝ) := iteratedDeriv k (fun x => f (b.1,x)) b.2
    have hF : AnalyticAt ℝ F a := ih
    have he := ((ContinuousLinearMap.apply ℝ ℝ ((0,1) : ℝ × ℝ)).analyticAt _).comp hF.fderiv
    refine he.congr ?_
    filter_upwards [hF.eventually_analyticAt] with b hb
    have h := hb.differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=fun x => (b.1,x))
      b.2 ((hasDerivAt_const b.2 b.1).prodMk (hasDerivAt_id' b.2))
    rw [iteratedDeriv_succ]
    exact h.deriv.symm

/-- All right derivatives in energy are analytic functions of tilt.
The joint extension is required only near the physical half-axis. -/
theorem analytic_right_jet (g : ℝ → C(ℝ,ℝ)) (k : ℕ) (z : ℝ)
    (hf : AnalyticAt ℝ f (z,0))
    (he : ∀ s, ⇑(g s) =ᶠ[𝓝[Set.Ici 0] 0] fun x => f (s,x)) :
    AnalyticAt ℝ (fun s => iteratedDerivWithin k (g s) (Set.Ici 0) 0) z := by
  have hh : AnalyticAt ℝ (fun s : ℝ => (s,(0:ℝ))) z :=
    analyticAt_id.prod analyticAt_const
  have h := (analytic_sections f k hf).comp_of_eq hh rfl
  refine h.congr ?_
  filter_upwards [hh.continuousAt.eventually hf.eventually_analyticAt] with s hs
  have ha : AnalyticAt ℝ (fun x => f (s,x)) 0 :=
    hs.comp (analyticAt_const.prod analyticAt_id)
  have eg : g s 0 = f (s,0) := (he s).eq_of_nhdsWithin (by simp)
  exact ((he s).iteratedDerivWithin_eq (n:=k) eg |>.trans
    (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici _) ha.contDiffAt
      (by simp))).symm

end Germ
end Radial

namespace First
open Radial
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open scoped InnerProductSpace

variable {n : ℕ} (f : First n) (p : Plaquette 4 n)

def pinned (g : SU2) : C(Field n × Field (doubleIndex n),ℝ) :=
  ⟨fun ω => f.original ω.2 * density n (4*f.β) (pin p g ω.1,ω.2),by
    have hc := continuous_pin_fixed p g
    fun_prop⟩

def observable : C(Field n × Field (doubleIndex n),ℝ) :=
  ⟨fun ω => f.debit ω.2,by fun_prop⟩

def direction (q : ℍ) : C(Field n × Field (doubleIndex n),ℝ) :=
  ⟨fun ω => 4*f.β * ⟪q * quaternion (pin p 1 ω.1 (linkAt p 0)),mean ω.2 (linkAt p 0)⟫_ℝ,
    by
      have hc := continuous_pin_fixed p 1
      have hm := continuous_mean (n:=n) (linkAt p 0)
      fun_prop⟩

theorem marginal_early (g : SU2) (z : ℝ) :
    marginal (f.generated z) p g = ∫ ω, f.pinned p g ω * Real.exp (z*f.observable ω) := by
  let G := fun ω => f.pinned p g ω * Real.exp (z*f.observable ω)
  have hi := integrable_continuous_fun volume (by unfold G; fun_prop : Continuous G)
  refine Eq.trans ?_ (integral_prod _ hi).symm
  change (∫ W, ∫ V, f.prior z V * density n (4*f.β) (pin p g W,V)) = _
  apply integral_congr_ae
  filter_upwards with W
  apply integral_congr_ae
  filter_upwards with V
  simp only [prior_apply,G,pinned,observable,ContinuousMap.coe_mk]
  ring

def axis : ℍ := ⟨0,1,0,0⟩

theorem pinned_ratio (g : SU2) (x u : ℝ)
    (hg : quaternion g = (1-x) • (1:ℍ) + u • axis) (ω : Field n × Field (doubleIndex n)) :
    f.pinned p g ω = f.pinned p 1 ω *
      Real.exp (-(x * f.direction p 1 ω) + u*f.direction p axis ω) := by
  simp only [pinned,ContinuousMap.coe_mk]
  rw [density_pin p (4*f.β) g,hg,add_sub_right_comm,
    show (1-x) • (1:ℍ) - 1 = (-x) • (1:ℍ) by
      rw [sub_smul,one_smul,neg_smul]; abel,
    add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,
    inner_add_left,real_inner_smul_left,real_inner_smul_left,
    ← mul_assoc (f.original ω.2) _ (Real.exp _)]
  congr 2
  simp only [direction,ContinuousMap.coe_mk,one_mul]
  ring

def extension := massExtension volume f.β (f.pinned p 1) f.observable
  (f.direction p 1) (f.direction p axis)

theorem angle_pair {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 2) :
    let g := representative y
    let u := √(1 - (1-y)^2)
    quaternion g = (1-y) • (1:ℍ) + u • axis ∧
    quaternion g⁻¹ = (1-y) • (1:ℍ) + (-u) • axis := by
  dsimp only
  rw [SU2WilsonAveragedLinearization.quaternion_inv_star]
  have hg : quaternion (representative y) = axialPoint (1-y) := by
    change (sphereHomeomorph (representative y)).val = _
    unfold representative
    dsimp only
    rw [sphereHomeomorph.apply_symm_apply]
    dsimp only
    rw [max_eq_right (by linarith only [hy.2]),
      min_eq_right (by linarith only [hy.1])]
  rw [hg]
  constructor <;> ext <;> simp <;> simp [axialPoint,axis]

theorem extension_eq (z x : ℝ) (hx : x/f.β ∈ Set.Icc (0:ℝ) 2) :
    f.extension p (z,x) = marginal (f.generated z) p (representative (x/f.β)) := by
  let g := representative (x/f.β)
  let u := √(1-(1-x/f.β)^2)
  obtain ⟨hp,hm⟩ := angle_pair hx
  have he : (quaternion g⁻¹).re = (quaternion g).re := by
    rw [SU2WilsonAveragedLinearization.quaternion_inv_star]
    simp
  have hg : marginal (f.generated z) p g⁻¹ = marginal (f.generated z) p g := by
    obtain ⟨a,ha⟩ := conjugate_of_real_part _ _ he
    rw [ha,marginal_conjugate _ (f.generated_gauge z)]
  have hu : 1 - (1-x/f.β)^2 = u^2 := (Real.sq_sqrt (by nlinarith only [hx.1,hx.2])).symm
  have hi (h : SU2) := integrable_continuous_fun volume (by fun_prop :
    Continuous (fun ω => f.pinned p h ω * Real.exp (z*f.observable ω)))
  rw [extension,eval_massExtension _ _ _ _ _ _ _ _ _ hu]
  refine Eq.trans ?_ (show (marginal (f.generated z) p g +
      marginal (f.generated z) p g⁻¹)/2 = _ from by rw [hg]; unfold g; ring)
  rw [marginal_early,marginal_early,← integral_add (hi g) (hi g⁻¹),← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [f.pinned_ratio p g (x/f.β) u hp, f.pinned_ratio p g⁻¹ (x/f.β) (-u) hm,cosh_eq,
    sub_eq_add_neg,neg_mul]
  simp only [exp_add]
  ring

theorem extension_pos (z : ℝ) : 0 < f.extension p (z,0) := by
  rw [extension_eq _ _ _ _ (by simp)]
  exact marginal_pos _ (f.generated_pos z) _ _

def logExtension (a : ℝ × ℝ) := log (f.extension p (a.1,0)) - log (f.extension p a)

theorem analytic_logExtension (z : ℝ) : AnalyticAt ℝ (f.logExtension p) (z,0) := by
  have hh : AnalyticAt ℝ (f.extension p) (z,0) := analytic_massExtension ..
  have hd := (analyticAt_log (f.extension_pos p z)).comp_of_eq hh rfl
  have h : AnalyticAt ℝ (fun a : ℝ × ℝ => (a.1,(0:ℝ))) (z,0) :=
    analyticAt_fst.prod analyticAt_const
  exact (hd.comp_of_eq h rfl).sub hd

theorem analytic_jet (hβ : 0 < f.β) (z : ℝ) (k : ℕ) :
    AnalyticAt ℝ (fun s => iteratedDerivWithin k
      (logProfile (f.generated s) (f.generated_pos s) f.β p) (Set.Ici 0) 0) z := by
  refine analytic_right_jet (f.logExtension p) _ _ _ (f.analytic_logExtension p z) ?_
  intro s
  have hh : representative 0 = 1 := by
    apply quaternion_injective
    rw [(angle_pair (y:=0) (by simp)).1]
    simp
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 2*f.β by positivity))] with x hx hx'
  have hu : x/f.β ∈ Set.Icc (0:ℝ) 2 := ⟨div_nonneg hx hβ.le,(div_le_iff₀ hβ).mpr
    (le_of_lt hx')⟩
  simp only [logExtension,extension_eq _ _ _ _ hu,extension_eq _ _ _ 0 (by simp),
    zero_div,hh,logProfile,ContinuousMap.coe_mk]

theorem analytic_subtraction (hβ : 0 < f.β) (z : ℝ) (x : ℝ) :
    AnalyticAt ℝ (fun s =>
      fourthTaylor (logProfile (f.generated s) (f.generated_pos s) f.β p) x) z := by
  have hc : AnalyticAt ℝ (fun s => logProfile (f.generated s)
      (f.generated_pos s) f.β p 0) z := by
    simpa using f.analytic_jet p hβ z 0
  simp only [fourthTaylor,ContinuousMap.coe_mk,taylorWithinEval_succ,
    taylor_within_zero_eval]
  have hr (m : ℕ) (u : ℝ) : AnalyticAt ℝ (fun s => u • iteratedDerivWithin m
      (logProfile (f.generated s) (f.generated_pos s) f.β p) (Set.Ici 0) 0) z :=
    (show AnalyticAt ℝ (fun _ : ℝ => u) z from analyticAt_const).smul (f.analytic_jet p hβ z m)
  exact (((hc.add (hr 1 _)).add (hr 2 _)).add (hr 3 _)).add (hr 4 _)

open WilsonBlockElimination (expectation)
def pinnedTilt (g : SU2) (z : ℝ) : C(Field n × Field (doubleIndex n),ℝ) :=
  ⟨fun ω => f.pinned p g ω * Real.exp (z*f.observable ω),by fun_prop⟩

theorem pinnedTilt_pos (g : SU2) (z : ℝ) (ω) : 0 < f.pinnedTilt p g z ω :=
  mul_pos (mul_pos (f.original_pos ω.2) (density_pos _ _ _)) (exp_pos _)

def pinnedMean (g : SU2) (z : ℝ) := expectation volume (f.pinnedTilt p g z) f.observable

theorem log_marginal_deriv (g : SU2) (z : ℝ) :
    HasDerivAt (fun s => log (marginal (f.generated s) p g)) (f.pinnedMean p g z) z := by
  have hc : Continuous (fun q : ℝ × (Field n × Field (doubleIndex n)) =>
      f.pinnedTilt p g q.1 q.2) := by
    simp only [pinnedTilt,ContinuousMap.coe_mk]
    fun_prop
  have hd (u : ℝ) (ω) : HasDerivAt (fun r => f.pinnedTilt p g r ω)
      (-(-1) * (f.pinnedTilt p g u ω * f.observable ω)) u := by
    apply ((((hasDerivAt_id' u).mul_const (f.observable ω)).exp).const_mul
      (f.pinned p g ω)).congr_deriv
    simp [pinnedTilt,mul_assoc]
  simp_rw [marginal_early]
  simpa only [neg_neg,one_mul] using! WilsonBoundaryResponse.hasDerivAt_logPartition volume
    (-1) _ (fun _ => f.observable) hc (by fun_prop) hd z (f.pinnedTilt_pos p g z)

def subtraction (z : ℝ) (x : ℝ) :=
  fourthTaylor (logProfile (f.generated z) (f.generated_pos z) f.β p) x

theorem regenerated_deriv (hβ : 0 < f.β) (z : ℝ) (W : Field n) :
    let x := f.β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p W
    HasDerivAt (fun s => f.regenerated s p x)
      (f.pinnedMean p 1 z - f.pinnedMean p (loop p W) z -
        deriv (fun s => f.subtraction p s x) z) z := by
  dsimp only
  simp_rw [f.regenerated_eq hβ.ne']
  exact ((f.log_marginal_deriv p 1 z).sub (f.log_marginal_deriv p (loop p W) z)).sub
    (f.analytic_subtraction p hβ z _).differentiableAt.hasDerivAt

end First
end Mettapedia.QuantumTheory.YangMills.WilsonRepeatedExtraction
