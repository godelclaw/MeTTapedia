/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonGeneratedPeak
import Mettapedia.QuantumTheory.YangMills.WilsonCycleResponse
import Mettapedia.QuantumTheory.YangMills.WilsonGeneratedSourceEntry
/-!
# Flat exterior forcing for the actual generated Wilson conditional

The next retained field is a constant unit imaginary quaternion, hence
flat. Fix every current link except one free second link at identity.
Every wholly exterior physical plaquette is then flat as well. Nevertheless
this is not a kernel-compatible boundary condition.

For the actual full first generated Wilson prior and its next normalized
kernel, with the same positive width s in both steps, an explicit unit
quaternion turn=(255-32I)/257 raises the joint weight by at least
exp(2s/257). The first Wilson coupling is arbitrary. Every maximizer of
the literal single-link conditional Haar density has chord at least
8/1285 from identity and physical plaquette potential at least 32/1651225.
All constants precede coupling and torus volume. Setting s=4betaStart
keeps the original calibration unchanged.

The prior bound follows from exact mixture reflection and gauge symmetry.
A lattice sum identity retains every ordered path and normalizer; no
finite lattice enumeration or Gaussian approximation is used. The declared
one-link density keeps the actual generated prior and next kernel.

This rules out inferring a quiet conditional center from physical
curvature regularity of a frozen exterior alone. It does not refute a
full-complement reserve: that estimate integrates the fluctuating collar,
including its relative kernel mismatch. No comparison of reference-normalized
bad activities, posterior variance or nonlinear iteration is asserted.
The maximizer is for the group Haar density, not a logarithmic-chart
density with a different Jacobian.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open MeasureTheory Finset
open scoped Quaternion Topology
open Mettapedia.QuantumTheory.YangMills
namespace Mettapedia.QuantumTheory.YangMills.WilsonFlatCollarForcing
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open SU2WilsonAveragedHessian SU2WilsonAveragedClassical WilsonGeneratedPeak

def axis : ℍ := ⟨0,1,0,0⟩
def turnQuaternion : ℍ := ⟨255/257,-32/257,0,0⟩
lemma norm_axis : ‖axis‖=1 := by
  have hh : Quaternion.normSq axis=1 := by rw [Quaternion.normSq_def']; norm_num [axis]
  rw [Quaternion.normSq_eq_norm_mul_self] at hh
  nlinarith [norm_nonneg axis]
lemma norm_turnQuaternion : ‖turnQuaternion‖=1 := by
  have hh : Quaternion.normSq turnQuaternion=1 := by rw [Quaternion.normSq_def']; norm_num [turnQuaternion]
  rw [Quaternion.normSq_eq_norm_mul_self] at hh
  nlinarith [norm_nonneg turnQuaternion]

def turn : SU2 := ⟨matrix turnQuaternion,matrix_mem turnQuaternion norm_turnQuaternion⟩
lemma quaternion_turn : quaternion turn=turnQuaternion := by
  apply matrix_injective
  rw [matrix_quaternion]
  rfl
lemma potential_turn : SU2WilsonBlockIntegration.potential turn=2/257 := by
  rw [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,quaternion_turn]
  norm_num [turnQuaternion]
def halfTurnElement : SU2 := WilsonCycleResponse.axisGroup 1
lemma conjugate_turn : halfTurnElement*turn*halfTurnElement⁻¹=turn⁻¹ := by
  apply quaternion_injective
  simp only [quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star,
    halfTurnElement,WilsonCycleResponse.quaternion_axisGroup,quaternion_turn]
  rw [WilsonCycleResponse.axisQuaternion_halfTurn]
  apply Quaternion.ext <;>
    norm_num [turnQuaternion,WilsonCycleResponse.quaternionHalfTurn_imI,
      WilsonCycleResponse.quaternionHalfTurn_imJ,WilsonCycleResponse.quaternionHalfTurn_imK,
      quaternionHalfTurn,axisSign,Fin.ext_iff]

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock
open WilsonGeneratedFisher SU2WilsonAveragedGauge

/-- The full first marginal has a quadratic lower envelope along this
single-link turn; no maximum hypothesis or incoming-density bound is used. -/
theorem actual_prior_single_lower (n : ℕ) (β : ℝ) {s : ℝ} (hs : 0≤s)
    (e : Link 4 (doubleIndex n)) :
    Real.exp (-2*s/257)*WilsonGeneratedSourceEntry.density n β s 1≤
      WilsonGeneratedSourceEntry.density n β s (Function.update 1 e turn) := by
  classical
  let P:=WilsonGeneratedSourceEntry.density n β s
  let v : Field (doubleIndex n):=Function.update 1 e turn
  have hp (w : Field (doubleIndex n)) : 0<P w:=WilsonGeneratedSourceEntry.density_pos n β s w
  have href:=mixture_reflection
    (volume : Measure (Field (doubleIndex (doubleIndex n)))) hs (actualCenters (doubleIndex n))
    (fun U l=>SU2WilsonAveragedPaths.norm_mean_le U l)
    (wilsonDensity (doubleIndex n) β) (wilsonDensity_pos (doubleIndex n) β) 1 v
  change (P 1)^2≤Real.exp (2*s*distanceCost v 1)*P v*P (fun i=>reflect 1 (v i)) at href
  have hg:=coarseDensity_gauge (doubleIndex n) s (wilsonDensity (doubleIndex n) β)
    (fun g U=>SU2WilsonAssembly.ScaleTwo.fineDensity_gauge (doubleIndex n) β g U)
    (fun _=>halfTurnElement) v
  change P (WilsonDyadicGeometry.gaugeAct (fun _=>halfTurnElement) v)=P v at hg
  have he : (fun i=>reflect 1 (v i))=WilsonDyadicGeometry.gaugeAct (fun _=>halfTurnElement) v := by
    funext i
    by_cases hi : i=e
    · subst i
      simp [v,reflect,WilsonDyadicGeometry.gaugeAct,conjugate_turn]
    · simp [v,reflect,WilsonDyadicGeometry.gaugeAct,hi]
  rw [he,hg] at href
  have hd : distanceCost v 1=2/257 := by
    simp [distanceCost,v,Function.update,apply_ite,potential_turn,SU2WilsonAssembly.Periodic.potential_one]
  rw [hd] at href
  have hexp : Real.exp (-2*s/257)^2*Real.exp (2*s*(2/257))=1 := by
    rw [pow_two,←Real.exp_add,←Real.exp_add]
    convert Real.exp_zero using 1
    congr 1
    ring
  have hscale:=mul_le_mul_of_nonneg_left href (sq_nonneg (Real.exp (-2*s/257)))
  have hsquare : (Real.exp (-2*s/257)*P 1)^2≤(P v)^2 := by
    have heq : Real.exp (-2*s/257)^2*(Real.exp (2*s*(2/257))*P v*P v)=
        (Real.exp (-2*s/257)^2*Real.exp (2*s*(2/257)))*(P v)^2 := by ring
    rw [heq,hexp,one_mul] at hscale
    simpa only [mul_pow] using hscale
  exact (sq_le_sq₀ (mul_pos (Real.exp_pos _) (hp 1)).le (hp v).le).mp hsquare

open WilsonBlockGauge SU2WilsonAveragedPaths SU2WilsonAveragedRooted

def nextLink (n : ℕ) : Link 4 n ≃ Link 4 n where
  toFun e:=(e.1+step e.2,e.2)
  invFun e:=(e.1-step e.2,e.2)
  left_inv e:=by simp
  right_inv e:=by simp

lemma nextLink_ne (n : ℕ) (e : Link 4 n) : nextLink n e≠e := by
  intro he
  have h : e.1+step e.2=e.1:=congrArg Prod.fst he
  have hh : (step (n:=n) e.2)=0:=add_left_cancel (a:=e.1) (by simpa using h)
  have hz:=congrFun hh e.2
  have : Fact (1<n+3):=⟨by omega⟩
  exact one_ne_zero (show (1 : ZMod (n+3))=0 by simpa only [step,ite_true,Pi.zero_apply] using hz)

lemma sum_adjacent_single {M : Type} [AddCommGroup M] {ι : Type} [Fintype ι] [DecidableEq ι]
    (σ : ι≃ι) (e : ι) (hne : σ e≠e) (h : SU2) (f : SU2→M) :
    (∑i,f ((Function.update 1 e h : ι→SU2) i*
      (Function.update 1 e h : ι→SU2) (σ i)))-(∑_i : ι,f 1)=
      2 • (f h-f 1) := by
  classical
  let U : ι→SU2:=Function.update 1 e h
  have hi (i : ι) : f (U i*U (σ i))-f 1=
      (if i=e then f h-f 1 else 0)+(if σ i=e then f h-f 1 else 0) := by
    by_cases he : i=e
    · subst i
      simp [U,hne]
    · by_cases hs : σ i=e
      · simp [U,he,hs]
      · simp [U,he,hs]
  have hs : (∑i,if σ i=e then f h-f 1 else 0)=f h-f 1:=by
    have hh:=σ.sum_comp (fun i=>if i=e then f h-f 1 else 0)
    simpa using hh
  rw [←Finset.sum_sub_distrib]
  change (∑i,(f (U i*U (σ i))-f 1))=_
  simp_rw [hi]
  rw [Finset.sum_add_distrib,hs]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_eq_left]
  rw [two_nsmul]

lemma sum_mean_pair (n : ℕ) (U : Field (doubleIndex n))
    (hU : gaugeFix U=U) :
    (∑l : Link 4 n,mean U l)=
      (1/16:ℝ) • ∑e : Link 4 (doubleIndex n),quaternion (U e*U (nextLink (doubleIndex n) e)) := by
  let f:=fun e : Link 4 (doubleIndex n)=>quaternion (U e*U (nextLink (doubleIndex n) e))
  have he (l : Link 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
      quaternion (path U l ε)=f (MaxwellAveragedBlock.cellPoint l.1 ε,l.2) := by
    rw [SU2WilsonAveragedClassical.path_eq_gaugeFix_pair,hU]
    rfl
  have hsum : (∑l : Link 4 n,∑ε : MaxwellAveragedBlock.Cell 4,
      f (MaxwellAveragedBlock.cellPoint l.1 ε,l.2))=∑e,f e := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm,Finset.sum_comm (s:=univ) (t:=(univ : Finset (Fin 4)))]
    apply Finset.sum_congr rfl
    intro μ _
    exact MaxwellAveragedBlock.sum_cells (fun z=>f (z,μ))
  simp only [mean,←Finset.smul_sum,he,hsum]
  rfl

def freeLink (n : ℕ) : Link 4 (doubleIndex n):=blockEdge (0,0) 1

def changedField (n : ℕ) (h : SU2) : Field (doubleIndex n):=Function.update 1 (freeLink n) h

lemma changedField_fixed (n : ℕ) (h : SU2) :
    gaugeFix (changedField n h)=changedField n h := by
  have ht (e : Link 4 (doubleIndex n)) (he : IsTree e) : changedField n h e=1 := by
    have hn : e≠freeLink n:=by intro heq;subst e;exact not_isTree_second (0,0) he
    simp [changedField,hn]
  rw [gaugeFix,coordinateGauge_eq_one _ ht]
  funext e
  simp [WilsonDyadicGeometry.gaugeAct]

lemma sum_mean_changed (n : ℕ) (h : SU2) :
    (∑l : Link 4 n,mean (changedField n h) l)-(∑l : Link 4 n,mean 1 l)=
      (1/8:ℝ) • (quaternion h-1) := by
  rw [sum_mean_pair n _ (changedField_fixed n h),sum_mean_pair n 1
    (by rw [gaugeFix,coordinateGauge_eq_one _ (by intros;simp)];ext;simp [WilsonDyadicGeometry.gaugeAct])]
  rw [←smul_sub]
  have hh:=sum_adjacent_single (nextLink (doubleIndex n)) (freeLink n)
    (nextLink_ne (doubleIndex n) (freeLink n)) h quaternion
  simp only [Pi.one_apply,one_mul,quaternion_one] at hh ⊢
  change (1/16:ℝ) • ((∑e,quaternion ((Function.update 1 (freeLink n) h : Field (doubleIndex n)) e*
      (Function.update 1 (freeLink n) h : Field (doubleIndex n)) (nextLink (doubleIndex n) e)))-∑_e : Link 4 (doubleIndex n),(1:ℍ))=_
  rw [hh]
  simp only [two_nsmul]
  module


lemma kernel_row_gain {s : ℝ} (hs : 0≤s) (q : ℍ) (hq : ‖q‖≤1) (v : SU2) :
    Real.exp (s*(pairing v q-pairing v 1))*rho s 1 v≤rho s q v := by
  have hz : Z s q≤Z s 1 :=
    (Real.log_le_log_iff (Z_pos s q) (Z_pos s 1)).mp
      (WilsonRegionalNormalization.logZ_norm_le hs hq)
  have hd:=div_le_div_of_nonneg_left (weight_pos s q v).le (Z_pos s q) hz
  have hw : Real.exp (s*(pairing v q-pairing v 1))*weight s 1 v=weight s q v := by
    simp only [weight,ContinuousMap.coe_mk,←Real.exp_add]
    congr 1
    ring
  rw [rho,rho,←mul_div_assoc,hw]
  exact hd

lemma product_kernel_gain (n : ℕ) {s : ℝ} (hs : 0≤s) (U : Field (doubleIndex n)) (v : SU2) :
    Real.exp (s*pairing v ((∑l : Link 4 n,mean U l)-(∑_l : Link 4 n,(1:ℍ))))*
      SU2WilsonAveragedBlock.density n s (fun _=>v,1)≤
        SU2WilsonAveragedBlock.density n s (fun _=>v,U) := by
  have hp:=Finset.prod_le_prod (s:=univ)
    (fun l _=>mul_nonneg (Real.exp_pos _).le (rho_pos s 1 v).le)
    (fun l _=>kernel_row_gain hs (mean U l) (norm_mean_le U l) v)
  have hsum : (∑l : Link 4 n,(pairing v (mean U l)-pairing v 1))=
      pairing v ((∑l : Link 4 n,mean U l)-(∑_l : Link 4 n,(1:ℍ))) := by
    simp only [pairing,inner_sub_right,inner_sum,Finset.sum_sub_distrib]
  simpa only [Finset.prod_mul_distrib,←Real.exp_sum,←Finset.mul_sum,hsum,
    SU2WilsonAveragedBlock.density,ContinuousMap.coe_mk,
    SU2WilsonAveragedLimit.mean_one] using hp

def retained : SU2 := ⟨matrix (-axis),matrix_mem (-axis) (by simpa using norm_axis)⟩
lemma quaternion_retained : quaternion retained= -axis := by
  apply matrix_injective
  rw [matrix_quaternion]
  rfl
lemma pairing_retained_gain : pairing retained ((1/8:ℝ) • (quaternion turn-1))=4/257 := by
  simp only [pairing,quaternion_retained,quaternion_turn]
  norm_num [Quaternion.inner_def,axis,turnQuaternion,Quaternion.re_mul,Quaternion.imI_mul,
    Quaternion.imJ_mul,Quaternion.imK_mul]

theorem full_kernel_gain (n : ℕ) {s : ℝ} (hs : 0≤s) :
    Real.exp (4*s/257)*SU2WilsonAveragedBlock.density n s (fun _=>retained,1)≤
      SU2WilsonAveragedBlock.density n s (fun _=>retained,changedField n turn) := by
  have h:=product_kernel_gain n hs (changedField n turn) retained
  have hd:=sum_mean_changed n turn
  simp only [SU2WilsonAveragedLimit.mean_one] at hd
  rw [hd,pairing_retained_gain] at h
  convert h using 1
  congr 2
  ring

/-- Exact joint-weight improvement at a flat but kernel-misaligned
frozen exterior. Both physical widths are the same s. -/
theorem actual_joint_gain (n : ℕ) (β : ℝ) {s : ℝ} (hs : 0≤s) :
    Real.exp (2*s/257)*
      (WilsonGeneratedSourceEntry.density n β s 1*
        SU2WilsonAveragedBlock.density n s (fun _=>retained,1))≤
      WilsonGeneratedSourceEntry.density n β s (changedField n turn)*
        SU2WilsonAveragedBlock.density n s (fun _=>retained,changedField n turn) := by
  have hp:=actual_prior_single_lower n β hs (freeLink n)
  have hk:=full_kernel_gain n hs
  have hm:=mul_le_mul hp hk
    (mul_nonneg (Real.exp_pos _).le (SU2WilsonAveragedBlock.density_pos n s _).le)
    (WilsonGeneratedSourceEntry.density_pos n β s _).le
  have he : Real.exp (-2*s/257)*Real.exp (4*s/257)=Real.exp (2*s/257) := by
    rw [←Real.exp_add]
    congr 1
    ring
  calc
    Real.exp (2*s/257)*
        (WilsonGeneratedSourceEntry.density n β s 1*
          SU2WilsonAveragedBlock.density n s (fun _=>retained,1))=
        (Real.exp (-2*s/257)*WilsonGeneratedSourceEntry.density n β s 1)*
          (Real.exp (4*s/257)*SU2WilsonAveragedBlock.density n s (fun _=>retained,1)) := by
      calc
        _=(Real.exp (-2*s/257)*Real.exp (4*s/257))*
          (WilsonGeneratedSourceEntry.density n β s 1*
            SU2WilsonAveragedBlock.density n s (fun _=>retained,1)) := by rw [he]
        _=_:=by ring
    _≤_:=hm

lemma retained_flat (n : ℕ) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (fun _=>retained)=0 := by
  have hh : holonomy (fun _i : Fin 4=>retained)=1:=by unfold holonomy;group
  simp only [SU2WilsonAssembly.ScaleTwo.totalAction_apply,hh,
    SU2WilsonAssembly.Periodic.potential_one,Finset.sum_const_zero]

lemma exterior_flat (n : ℕ) (h : SU2) (p : Plaquette 4 (doubleIndex n))
    (hp : freeLink n∉support p) :
    holonomy (fun i=>changedField n h (linkAt p i))=1 := by
  have he (i : Fin 4) : linkAt p i≠freeLink n := by
    intro hi
    exact hp (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)
  simp [changedField,Function.update_of_ne (he _),holonomy]

def witnessPlaquette (n : ℕ) : Plaquette 4 (doubleIndex n) :=
  ((freeLink n).1,⟨(0,1),by decide⟩)
lemma witness_holonomy (n : ℕ) (h : SU2) :
    holonomy (fun i=>changedField n h (linkAt (witnessPlaquette n) i))=h := by
  have h0 : linkAt (witnessPlaquette n) 0=freeLink n:=rfl
  have he (i : Fin 4) (hi : i≠0) : linkAt (witnessPlaquette n) i≠freeLink n := by
    intro hh
    exact hi ((linkAt_injective (witnessPlaquette n)) (hh.trans h0.symm))
  simp [holonomy,changedField,h0,he 1 (by decide),he 2 (by decide),he 3 (by decide)]
lemma witness_curvature (n : ℕ) :
    SU2WilsonBlockIntegration.potential
      (holonomy (fun i=>changedField n turn (linkAt (witnessPlaquette n) i)))=2/257 := by
  rw [witness_holonomy,potential_turn]


lemma sum_mean_norm_changed (n : ℕ) (h : SU2) :
    (∑l : Link 4 n,‖mean (changedField n h) l-1‖)≤(1/8:ℝ)*‖quaternion h-1‖ := by
  let U:=changedField n h
  let f:=fun e : Link 4 (doubleIndex n)=>‖quaternion (U e*U (nextLink (doubleIndex n) e))-1‖
  have he (l : Link 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
      quaternion (path U l ε)=quaternion (U (MaxwellAveragedBlock.cellPoint l.1 ε,l.2)*
        U (nextLink (doubleIndex n) (MaxwellAveragedBlock.cellPoint l.1 ε,l.2))) := by
    rw [SU2WilsonAveragedClassical.path_eq_gaugeFix_pair,changedField_fixed]
    rfl
  have hl (l : Link 4 n) : ‖mean U l-1‖≤
      (1/16:ℝ)*(∑ε : MaxwellAveragedBlock.Cell 4,f (MaxwellAveragedBlock.cellPoint l.1 ε,l.2)) := by
    have hh:=norm_sum_le (s:=univ) (f:=fun ε : MaxwellAveragedBlock.Cell 4=>quaternion (path U l ε)-1)
    have hc : (1/16:ℝ) • (∑ε : MaxwellAveragedBlock.Cell 4,(1:ℍ))=1 := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin]
      rw [←Nat.cast_smul_eq_nsmul ℝ,smul_smul]
      norm_num
    rw [show mean U l-1=(1/16:ℝ) • (∑ε : MaxwellAveragedBlock.Cell 4,(quaternion (path U l ε)-1)) by
      rw [Finset.sum_sub_distrib,smul_sub,hc];rfl,norm_smul]
    simp only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/16)]
    exact mul_le_mul_of_nonneg_left (by simpa only [he,f] using hh) (by norm_num)
  have hsum : (∑l : Link 4 n,∑ε : MaxwellAveragedBlock.Cell 4,
      f (MaxwellAveragedBlock.cellPoint l.1 ε,l.2))=∑e,f e := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm,Finset.sum_comm (s:=univ) (t:=(univ : Finset (Fin 4)))]
    apply Finset.sum_congr rfl
    intro μ _
    exact MaxwellAveragedBlock.sum_cells (fun z=>f (z,μ))
  have hh:=sum_adjacent_single (nextLink (doubleIndex n)) (freeLink n)
    (nextLink_ne (doubleIndex n) (freeLink n)) h (fun u=>‖quaternion u-1‖)
  simp only [quaternion_one,sub_self,norm_zero,Finset.sum_const_zero,sub_zero,
    two_nsmul] at hh
  have hi:=Finset.sum_le_sum (s:=univ) (fun l _=>hl l)
  rw [←Finset.mul_sum,hsum] at hi
  change (∑l : Link 4 n,‖mean U l-1‖)≤_
  change (∑e,f e)=‖quaternion h-1‖+‖quaternion h-1‖ at hh
  rw [hh] at hi
  exact hi.trans_eq (by ring)

lemma slice_log_modulus (n : ℕ) (β : ℝ) {s : ℝ} (hs : 0≤s) (h : SU2) :
    |Real.log (WilsonGeneratedSourceEntry.density n β s (changedField n h)*
        SU2WilsonAveragedBlock.density n s (fun _=>retained,changedField n h))-
      Real.log (WilsonGeneratedSourceEntry.density n β s 1*
        SU2WilsonAveragedBlock.density n s (fun _=>retained,1))|≤
        (5*s/4)*‖quaternion h-1‖ := by
  have hp:=WilsonRegionalMinimum.coarseDensity_log_modulus (doubleIndex n) hs
    (wilsonDensity (doubleIndex n) β) (wilsonDensity_pos (doubleIndex n) β)
    (changedField n h) 1
  have hsum : (∑e : Link 4 (doubleIndex n),WilsonRegionalMinimum.chordDistance (changedField n h e) 1)=
      ‖quaternion h-1‖ := by
    simp [changedField,Function.update,WilsonRegionalMinimum.chordDistance,ite_sub,apply_ite]
  simp only [Pi.one_apply] at hp
  rw [hsum] at hp
  change |Real.log (WilsonGeneratedSourceEntry.density n β s (changedField n h))-
    Real.log (WilsonGeneratedSourceEntry.density n β s 1)|≤_ at hp
  have hk : |Real.log (SU2WilsonAveragedBlock.density n s (fun _=>retained,changedField n h))-
      Real.log (SU2WilsonAveragedBlock.density n s (fun _=>retained,1))|≤
        (s/4)*‖quaternion h-1‖ := by
    simp only [SU2WilsonAveragedBlock.density,ContinuousMap.coe_mk]
    rw [Real.log_prod (fun l _=>(rho_pos s _ retained).ne'),Real.log_prod (fun l _=>(rho_pos s _ retained).ne'),
      ←Finset.sum_sub_distrib]
    have hh:=(Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (s:=univ) (fun l _=>
      WilsonRegionalMinimum.log_rho_input_modulus hs (mean (changedField n h) l) (mean 1 l) retained))
    simp only [SU2WilsonAveragedLimit.mean_one,←Finset.mul_sum] at hh
    have ht:=mul_le_mul_of_nonneg_left (sum_mean_norm_changed n h) (by positivity : 0≤2*s)
    have hc : 2*s*((1/8)*‖quaternion h-1‖)=(s/4)*‖quaternion h-1‖:=by ring
    rw [hc] at ht
    simpa only [SU2WilsonAveragedLimit.mean_one] using hh.trans ht
  rw [Real.log_mul (WilsonGeneratedSourceEntry.density_pos n β s _).ne' (SU2WilsonAveragedBlock.density_pos n s _).ne',
    Real.log_mul (WilsonGeneratedSourceEntry.density_pos n β s _).ne' (SU2WilsonAveragedBlock.density_pos n s _).ne']
  have heq : ∀a b c d : ℝ,a+b-(c+d)=(a-c)+(b-d):=by intros;ring
  rw [heq]
  exact (abs_add_le _ _).trans ((add_le_add hp hk).trans_eq (by ring))


@[simp] lemma changedField_one (n : ℕ) : changedField n 1=1 := by
  funext e
  by_cases he : e=freeLink n <;> simp [changedField,he]

@[fun_prop] lemma continuous_changedField (n : ℕ) : Continuous (changedField n) := by
  unfold changedField
  fun_prop

/-- The literal one-link conditional density relative to probability Haar.
All other current links are fixed at identity; older fields remain integrated. -/
def sliceWeight (n : ℕ) (β s : ℝ) : C(SU2,ℝ):=
  ⟨fun h=>WilsonGeneratedSourceEntry.density n β s (changedField n h)*
    SU2WilsonAveragedBlock.density n s (fun _=>retained,changedField n h),by fun_prop⟩
lemma sliceWeight_pos (n : ℕ) (β s : ℝ) (h : SU2) : 0<sliceWeight n β s h:=
  mul_pos (WilsonGeneratedSourceEntry.density_pos n β s _) (SU2WilsonAveragedBlock.density_pos n s _)

lemma slice_gain (n : ℕ) (β : ℝ) {s : ℝ} (hs : 0≤s) :
    Real.exp (2*s/257)*sliceWeight n β s 1≤sliceWeight n β s turn := by
  simpa only [sliceWeight,ContinuousMap.coe_mk,changedField_one] using actual_joint_gain n β hs

/-- Constants precede every coupling and volume; the slice is the full
first generated prior times its actual next normalized kernel. -/
theorem maximizer_chord_lower (n : ℕ) (β : ℝ) {s : ℝ} (hs : 0<s) (h : SU2)
    (hmax : ∀u,sliceWeight n β s u≤sliceWeight n β s h) :
    (8/1285:ℝ)≤‖quaternion h-1‖ := by
  have hg:=(slice_gain n β hs.le).trans (hmax turn)
  have hl:=Real.log_le_log (mul_pos (Real.exp_pos _) (sliceWeight_pos n β s 1)) hg
  rw [Real.log_mul (Real.exp_ne_zero _) (sliceWeight_pos n β s 1).ne',Real.log_exp] at hl
  have hb : |Real.log (sliceWeight n β s h)-Real.log (sliceWeight n β s 1)|≤
      (5*s/4)*‖quaternion h-1‖ := by
    simpa only [sliceWeight,ContinuousMap.coe_mk,changedField_one] using slice_log_modulus n β hs.le h
  have hh:=(le_abs_self (Real.log (sliceWeight n β s h)-Real.log (sliceWeight n β s 1))).trans hb
  have hx : s*(2/257)≤s*((5/4)*‖quaternion h-1‖):=by nlinarith only [hl,hh]
  have hy:=(mul_le_mul_iff_right₀ hs).mp hx
  linarith only [hy]

/-- A conditional maximum exists on the full compact group and stays
a fixed chord away from the only flat continuation. -/
theorem exists_nonflat_maximizer (n : ℕ) (β : ℝ) {s : ℝ} (hs : 0<s) :
    ∃h : SU2,(∀u,sliceWeight n β s u≤sliceWeight n β s h) ∧
      (8/1285:ℝ)≤‖quaternion h-1‖ := by
  obtain ⟨h,_,hh⟩:=isCompact_univ.exists_isMaxOn (show (Set.univ : Set SU2).Nonempty from ⟨1,Set.mem_univ _⟩)
    (sliceWeight n β s).continuous.continuousOn
  have hmax : ∀u,sliceWeight n β s u≤sliceWeight n β s h:=fun u=>hh (Set.mem_univ u)
  exact ⟨h,hmax,maximizer_chord_lower n β hs h hmax⟩


lemma maximizer_curvature_lower (n : ℕ) (β : ℝ) {s : ℝ} (hs : 0<s) (h : SU2)
    (hmax : ∀u,sliceWeight n β s u≤sliceWeight n β s h) :
    (32/1651225:ℝ)≤SU2WilsonBlockIntegration.potential
      (holonomy (fun i=>changedField n h (linkAt (witnessPlaquette n) i))) := by
  rw [witness_holonomy]
  have hc:=maximizer_chord_lower n β hs h hmax
  have hsq:=(sq_le_sq₀ (by norm_num : (0:ℝ)≤8/1285) (norm_nonneg (quaternion h-1))).mpr hc
  rw [SU2WilsonCoordinates.norm_quaternion_sub_one_sq] at hsq
  norm_num at hsq ⊢
  linarith only [hsq]

end Mettapedia.QuantumTheory.YangMills.WilsonFlatCollarForcing
