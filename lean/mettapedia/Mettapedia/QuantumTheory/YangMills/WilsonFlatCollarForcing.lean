/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonGeneratedPeak
import Mettapedia.QuantumTheory.YangMills.WilsonCycleResponse
import Mettapedia.QuantumTheory.YangMills.WilsonGeneratedSourceEntry
import Mettapedia.QuantumTheory.YangMills.WilsonRegionalSourceErasure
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

The physical single-link family is also represented in the actual rooted
coordinates. Erasing its free coordinate sets the physical link to the
retained unit imaginary quaternion. It creates plaquette potential one,
and the complete winding reference has energy at least the Wilson reserve,
although the original physical field can be exactly flat. The raw source's
erasure factor consequently has no coupling-independent cap. Its exact
cancellation and the same-variable reference partition must be retained.
The incoming full Wilson integral is a class function of this physical link;
no restriction of the integrated fine field to a subgroup is involved.

A second calibration fixes an older flat field whose incoming means all
have unit norm, retains the identity field and fixes the current exterior
at identity. Every maximum of its literal two-kernel one-link profile has
physical witness potential at least `49/200`. The fixed first-edge incoming
row has relative factor `exp(-s)`. At the frozen width `s=4*betaStart`, that
row pays the complete winding source and the `betaStart*S/288` curvature
debit with remainder `exp(-betaStart/8)`, uniformly in reference index and
selected source set. The same positive reference is retained after Haar
integration. Its right numerator raises just this row to its unit-direction
peak; that numerator/reference ratio is NOT bounded here. The old field in
this calibration is fixed, rather than the full generated older-field
integral. It is not a new source-entry, activity or signed-reserve gate.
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
  have hp:=Finset.prod_le_prod₀ (s:=univ)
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

lemma changed_kernel_log_modulus (n : ℕ) {s : ℝ} (hs : 0≤s) (V : Field n) (h : SU2) :
    |Real.log (SU2WilsonAveragedBlock.density n s (V,changedField n h))-
      Real.log (SU2WilsonAveragedBlock.density n s (V,1))|≤(s/4)*‖quaternion h-1‖ := by
  simp only [SU2WilsonAveragedBlock.density,ContinuousMap.coe_mk]
  rw [Real.log_prod (fun l _=>(rho_pos s _ (V l)).ne'),
    Real.log_prod (fun l _=>(rho_pos s _ (V l)).ne'),←sum_sub_distrib]
  have hh := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=univ) (fun l _=>
    WilsonRegionalMinimum.log_rho_input_modulus hs (mean (changedField n h) l) (mean 1 l) (V l)))
  simp only [SU2WilsonAveragedLimit.mean_one,←mul_sum] at hh
  have ht := mul_le_mul_of_nonneg_left (sum_mean_norm_changed n h) (show 0≤2*s by positivity)
  have hc : 2*s*((1/8)*‖quaternion h-1‖)=(s/4)*‖quaternion h-1‖ := by ring
  rw [hc] at ht
  simpa only [SU2WilsonAveragedLimit.mean_one] using hh.trans ht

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
  have hk := changed_kernel_log_modulus n hs (fun _=>retained) h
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

open scoped Classical
open WilsonBlockGauge SU2WilsonAveragedRooted SU2WilsonAveragedHaarFrames
open SU2WilsonAveragedRegional

/-- Actual rooted Haar coordinates of the physical one-link family. -/
def physicalRootConfig (n : ℕ) (h : SU2) : RootConfig n
  | .inl l => changedField n h (blockEdge l 1)*retained⁻¹
  | .inr j => changedField n h j.val.val*(referenceLift (fun _=>retained) j.val.val)⁻¹

lemma rootedSection_physicalRootConfig (n : ℕ) (h : SU2) :
    rootedSection n (fun _=>retained) (physicalRootConfig n h)=changedField n h := by
  rw [rootedSection_eq_extendNoise]
  funext e
  obtain ⟨s,rfl⟩:=(blockIndexEquiv 4 n).surjective e
  rcases s with (l|l)|j
  · have ht:=isTree_first l
    have hn : blockEdge l 0≠freeLink n:=by
      intro he;rw [he] at ht;exact not_isTree_second (0,0) ht
    change extendNoise n _ ((blockIndexEquiv 4 n) (.inl (.inl l)))*_= _
    rw [extendNoise_index]
    change 1*referenceLift (fun _=>retained) (blockEdge l 0)=changedField n h (blockEdge l 0)
    rw [referenceLift_tree _ _ ht]
    simp only [changedField,Function.update_of_ne hn,Pi.one_apply,mul_one]
  · have hr:=congrFun (blockField_referenceLift (fun _ : Link 4 n=>retained)) l
    change referenceLift (fun _=>retained) (blockEdge l 0)*referenceLift (fun _=>retained) (blockEdge l 1)=retained at hr
    rw [referenceLift_tree _ _ (isTree_first l),one_mul] at hr
    change extendNoise n _ ((blockIndexEquiv 4 n) (.inl (.inr l)))*_= _
    rw [extendNoise_index]
    change (changedField n h (blockEdge l 1)*retained⁻¹)*referenceLift (fun _=>retained) (blockEdge l 1)=_
    rw [hr]
    simp only [mul_assoc,inv_mul_cancel,mul_one,blockIndexEquiv_second]
  · change extendNoise n _ ((blockIndexEquiv 4 n) (.inr j))*_= _
    rw [extendNoise_index]
    change (if hj : IsTree j.val then 1 else physicalRootConfig n h (.inr ⟨j,hj⟩))*referenceLift (fun _=>retained) j.val=changedField n h j.val
    by_cases hj : IsTree j.val
    · have hn : j.val≠freeLink n:=by intro he;rw [he] at hj;exact not_isTree_second (0,0) hj
      rw [dite_eq_left hj,referenceLift_tree _ _ hj]
      simp only [changedField,Function.update_of_ne hn,Pi.one_apply,mul_one]
    · rw [dite_eq_right hj]
      simp only [physicalRootConfig]
      group

/-- The selected independent second-link coordinate. -/
def physicalRootIndex (n : ℕ) : RootIndex n:=.inl (0,0)
lemma rootLink_physicalRootIndex (n : ℕ) : rootLink n (physicalRootIndex n)=freeLink n := by
  simp only [physicalRootIndex,rootLink,blockIndexEquiv_second,freeLink]

lemma erased_physicalRootConfig (n : ℕ) (h : SU2) :
    WilsonRegionalSourceErasure.erase {physicalRootIndex n} (physicalRootConfig n h)=
      physicalRootConfig n retained := by
  funext r
  by_cases hr : r=physicalRootIndex n
  · subst r
    simp [WilsonRegionalSourceErasure.erase,physicalRootConfig,physicalRootIndex,changedField,freeLink]
  · have he : rootLink n r≠freeLink n:=by
      intro he;apply hr;apply rootLink_injective n;exact he.trans (rootLink_physicalRootIndex n).symm
    cases r with
    | inl l=>
      change blockEdge l 1≠freeLink n at he
      simp only [WilsonRegionalSourceErasure.erase,Finset.mem_singleton,ite_eq_right hr,physicalRootConfig,changedField,Function.update_of_ne he]
    | inr j=>
      change j.val.val≠freeLink n at he
      simp only [WilsonRegionalSourceErasure.erase,Finset.mem_singleton,ite_eq_right hr,physicalRootConfig,changedField,Function.update_of_ne he]

lemma physical_erasure_baseline (n : ℕ) (h : SU2) :
    rootedSection n (fun _=>retained)
      (WilsonRegionalSourceErasure.erase {physicalRootIndex n} (physicalRootConfig n h))=
        changedField n retained := by
  rw [erased_physicalRootConfig,rootedSection_physicalRootConfig]

lemma physical_erasure_curvature (n : ℕ) (h : SU2) :
    SU2WilsonBlockIntegration.potential
      (holonomy (fun i=>rootedSection n (fun _=>retained)
        (WilsonRegionalSourceErasure.erase {physicalRootIndex n} (physicalRootConfig n h))
          (linkAt (witnessPlaquette n) i)))=1 := by
  rw [physical_erasure_baseline,witness_holonomy]
  simp only [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,quaternion_retained]
  change (1:ℝ)-(-0)=1
  norm_num
lemma physical_erasure_reference_lower (n j : ℕ) (h : SU2) :
    WilsonKineticReference.wilsonReserve≤WilsonKineticWinding.integerEnergy j univ
      (rootedSection n (fun _=>retained)
        (WilsonRegionalSourceErasure.erase {physicalRootIndex n} (physicalRootConfig n h))) := by
  let U:=rootedSection n (fun _=>retained)
    (WilsonRegionalSourceErasure.erase {physicalRootIndex n} (physicalRootConfig n h))
  have hp : (1:ℝ)≤SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U := by
    rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
    have hh:=Finset.single_le_sum (s:=(univ : Finset (Plaquette 4 (doubleIndex n))))
      (f:=fun p=>SU2WilsonBlockIntegration.potential (holonomy (fun i=>U (linkAt p i))))
      (fun p _=>(SU2WilsonBlockIntegration.potential_bounds _).1) (Finset.mem_univ (witnessPlaquette n))
    rw [show SU2WilsonBlockIntegration.potential (holonomy (fun i=>U (linkAt (witnessPlaquette n) i)))=1 from physical_erasure_curvature n h] at hh
    exact hh
  have hs:=(mul_le_mul_of_nonneg_left hp WilsonKineticReference.wilsonReserve_pos.le).trans
    (WilsonKineticWinding.integerEnergy_lower j U)
  simpa only [mul_one] using hs

lemma flat_physical_reference_zero (n j : ℕ) :
    WilsonKineticWinding.integerEnergy j univ (changedField n 1)=0 := by
  rw [changedField_one]
  have ha : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (1 : Field (doubleIndex n))=0 := by
    rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
    apply Finset.sum_eq_zero
    intro p _
    simp [holonomy,SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,quaternion_one]
  have hu:=WilsonKineticWinding.integerEnergy_upper (n:=doubleIndex n) j 1
  rw [ha,mul_zero] at hu
  exact le_antisymm hu (WilsonKineticWinding.integerEnergy_nonneg j univ 1)

/-- The raw source's actual erased baseline is positive even when the
physical current field and its exterior are exactly flat. -/
lemma physical_erasure_reference_jump (n j : ℕ) :
    WilsonKineticReference.wilsonReserve≤
      WilsonKineticWinding.integerEnergy j univ
        (rootedSection n (fun _=>retained)
          (WilsonRegionalSourceErasure.erase {physicalRootIndex n} (physicalRootConfig n 1)))-
        WilsonKineticWinding.integerEnergy j univ (changedField n 1) := by
  rw [flat_physical_reference_zero,sub_zero]
  exact physical_erasure_reference_lower n j 1

lemma raw_erasure_source_lower (n j : ℕ) {β : ℝ} (hβ : 0≤β) (h : SU2) :
    Real.exp (WilsonKineticResponse.sourceRate*β*WilsonKineticReference.wilsonReserve)≤
      Real.exp (WilsonKineticResponse.sourceRate*β*WilsonKineticWinding.integerEnergy j univ
        (rootedSection n (fun _=>retained)
          (WilsonRegionalSourceErasure.erase {physicalRootIndex n} (physicalRootConfig n h)))) := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (physical_erasure_reference_lower n j h)
    (mul_nonneg WilsonKineticResponse.sourceRate_pos.le hβ)

/-- The full incoming Wilson integral is a class function of its single
physical link; the integrated fine field is not restricted to a subgroup. -/
lemma actual_prior_single_conjugate (n : ℕ) (β s : ℝ) (h g : SU2) :
    WilsonGeneratedSourceEntry.density n β s (changedField n (g*h*g⁻¹))=
      WilsonGeneratedSourceEntry.density n β s (changedField n h) := by
  have hg:=coarseDensity_gauge (doubleIndex n) s
    (SU2WilsonAveragedBlock.wilsonDensity (doubleIndex n) β)
    (fun a U=>SU2WilsonAssembly.ScaleTwo.fineDensity_gauge (doubleIndex n) β a U)
    (fun _=>g) (changedField n h)
  have he : WilsonDyadicGeometry.gaugeAct (fun _=>g) (changedField n h)=changedField n (g*h*g⁻¹) := by
    funext e
    by_cases hh : e=freeLink n
    · subst e;simp [WilsonDyadicGeometry.gaugeAct,changedField]
    · simp [WilsonDyadicGeometry.gaugeAct,changedField,hh]
  change WilsonGeneratedSourceEntry.density n β s (WilsonDyadicGeometry.gaugeAct (fun _=>g) (changedField n h))=_ at hg
  rw [he] at hg
  exact hg

attribute [local irreducible] WilsonKineticResponse.sourceRate

/-- The erased raw-source factor cannot have a coupling-independent cap,
even at one fixed volume with physically flat original data. This does
not concern the complete normalized source integral, whose other factors
must remain coupled to this baseline. -/
theorem not_uniform_raw_erasure_baseline (n j : ℕ) :
    ¬∃C : ℝ,∀β : ℝ,0≤β→
      Real.exp (WilsonKineticResponse.sourceRate*β*WilsonKineticWinding.integerEnergy j univ
        (rootedSection n (fun _=>retained)
          (WilsonRegionalSourceErasure.erase {physicalRootIndex n} (physicalRootConfig n 1))))≤C := by
  rintro ⟨C,hC⟩
  let a:=max C 0+1
  let β:=a/(WilsonKineticResponse.sourceRate*WilsonKineticReference.wilsonReserve)
  have ha : 0<a:=by dsimp only [a];linarith only [le_max_right C 0]
  have hd : 0<WilsonKineticResponse.sourceRate*WilsonKineticReference.wilsonReserve:=
    mul_pos WilsonKineticResponse.sourceRate_pos WilsonKineticReference.wilsonReserve_pos
  have hβ : 0≤β:=(div_pos ha hd).le
  have hx : WilsonKineticResponse.sourceRate*β*WilsonKineticReference.wilsonReserve=a := by
    dsimp only [β]
    field_simp [WilsonKineticResponse.sourceRate_pos.ne',WilsonKineticReference.wilsonReserve_pos.ne']
  have hl:=raw_erasure_source_lower n j hβ 1
  rw [hx] at hl
  have hh:=(Real.add_one_le_exp a).trans (hl.trans (hC β hβ))
  dsimp only [a] at hh
  linarith only [hh,le_max_left C 0]

lemma changedField_mean_annulus (n : ℕ) (h : SU2) (l : Link 4 n) :
    (3/4:ℝ)≤‖mean (changedField n h) l‖ := by
  have hc : ‖quaternion h-1‖≤2 := (norm_sub_le _ _).trans_eq (by rw [norm_quaternion,norm_one];norm_num)
  have hs:=sum_mean_norm_changed n h
  have hi:=Finset.single_le_sum (s:=(univ : Finset (Link 4 n)))
    (f:=fun l=>‖mean (changedField n h) l-1‖) (fun _ _=>norm_nonneg _) (Finset.mem_univ l)
  have ht:=norm_sub_le (mean (changedField n h) l) (mean (changedField n h) l-1)
  simp only [sub_sub_cancel,norm_one] at ht
  nlinarith only [hc,hs,hi,ht]

lemma patched_physical_field (n : ℕ)
    (u : ({physicalRootIndex n} : Finset (RootIndex n))→SU2) :
    rootedSection n (fun _=>retained)
      (Function.updateFinset (physicalRootConfig n 1) {physicalRootIndex n} u)=
      changedField n (u ⟨physicalRootIndex n,by simp⟩*retained) := by
  let h:=u ⟨physicalRootIndex n,by simp⟩*retained
  have he : Function.updateFinset (physicalRootConfig n 1) {physicalRootIndex n} u=
      physicalRootConfig n h := by
    funext r
    by_cases hr : r=physicalRootIndex n
    · subst r
      simp [Function.updateFinset,physicalRootConfig,physicalRootIndex,changedField,freeLink,h]
    · have h1:=congrFun (erased_physicalRootConfig n 1) r
      have hh:=congrFun (erased_physicalRootConfig n h) r
      simp only [WilsonRegionalSourceErasure.erase,Finset.mem_singleton,ite_eq_right hr] at h1 hh
      simp only [Function.updateFinset,Finset.mem_singleton,dite_eq_right hr]
      exact h1.trans hh.symm
  rw [he,rootedSection_physicalRootConfig]

/-- The forced flat-exterior family has a volume-uniform actual joint
Haar denominator bound despite its nonquiet physical maximum. -/
theorem exists_forcing_peak_partition_lower (n : ℕ) (β : ℝ) {s : ℝ} (hs : 0≤s) :
    ∃w : ({physicalRootIndex n} : Finset (RootIndex n))→SU2,
      (∀u,WilsonRegionalMinimum.currentWeight n s (wilsonDensity (doubleIndex n) β)
        (fun _=>retained) (Function.updateFinset (physicalRootConfig n 1) {physicalRootIndex n} u)≤
        WilsonRegionalMinimum.currentWeight n s (wilsonDensity (doubleIndex n) β)
        (fun _=>retained) (Function.updateFinset (physicalRootConfig n 1) {physicalRootIndex n} w)) ∧
      WilsonRegionalMinimum.currentWeight n s (wilsonDensity (doubleIndex n) β)
        (fun _=>retained) (Function.updateFinset (physicalRootConfig n 1) {physicalRootIndex n} w)*
          SU2WilsonBlockIntegration.Thermal.laplace (jointPeakScale s)≤
        ∫u : ({physicalRootIndex n} : Finset (RootIndex n))→SU2,
          WilsonRegionalMinimum.currentWeight n s (wilsonDensity (doubleIndex n) β)
            (fun _=>retained) (Function.updateFinset (physicalRootConfig n 1) {physicalRootIndex n} u) := by
  let S : Finset (RootIndex n):={physicalRootIndex n}
  let F : C(S→SU2,ℝ):=(WilsonRegionalMinimum.currentWeight n s (wilsonDensity (doubleIndex n) β)
    (fun _=>retained)).comp ⟨Function.updateFinset (physicalRootConfig n 1) S,
      WilsonPinnedIntegral.continuous_updateFinset _ S⟩
  obtain ⟨w,_,hw⟩:=isCompact_univ.exists_isMaxOn Set.univ_nonempty F.continuous.continuousOn
  have hmax : ∀u,F u≤F w:=fun u=>hw (Set.mem_univ u)
  have hp:=current_peak_partition_lower_annular n hs (wilsonDensity (doubleIndex n) β)
    (wilsonDensity_pos (doubleIndex n) β) (fun _=>retained) S (physicalRootConfig n 1) w hmax
    (by intro l _;rw [patched_physical_field];exact changedField_mean_annulus n _ l)
  exact ⟨w,hmax,by simpa only [S,Finset.card_singleton,pow_one] using hp⟩

open scoped InnerProductSpace
open SU2WilsonAveragedKernel SU2WilsonAveragedClassical
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration SU2WilsonAveragedPaths
open SU2WilsonAveragedRooted WilsonBlockGauge WilsonRegionalMinimum
open WilsonKineticReference WilsonKineticWinding WilsonKineticWindingSources WilsonRegionalSourceErasure

/-- A literal flat older field; every incoming normalized-kernel mean is a unit quaternion. -/
def frameInput (n : ℕ) : Field (doubleIndex (doubleIndex n)) :=
  referenceLift (fun _ : Link 4 (doubleIndex n)=>retained)

lemma frameInput_mean (n : ℕ) (e : Link 4 (doubleIndex n)) :
    mean (frameInput n) e=quaternion retained := mean_referenceLift _ _

lemma frameInput_flat (n : ℕ) :
    SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex (doubleIndex n)) (frameInput n)=0 := by
  rw [frameInput,SU2WilsonAssembly.ScaleTwo.totalAction_referenceLift,retained_flat,mul_zero]

lemma frameInput_annular (n : ℕ) (e : Link 4 (doubleIndex n)) : ‖mean (frameInput n) e‖=1 := by
  rw [frameInput_mean,norm_quaternion]

/-- The old field is fixed here; it is not integrated out as in sliceWeight. -/
def frameProfile (n : ℕ) (s : ℝ) : C(SU2,ℝ) :=
  ⟨fun h=>SU2WilsonAveragedBlock.density (doubleIndex n) s (changedField n h,frameInput n)*
    SU2WilsonAveragedBlock.density n s (1,changedField n h),by fun_prop⟩

lemma frameProfile_pos (n : ℕ) (s : ℝ) (h : SU2) : 0<frameProfile n s h :=
  mul_pos (SU2WilsonAveragedBlock.density_pos _ _ _) (SU2WilsonAveragedBlock.density_pos _ _ _)

lemma retained_pairings : pairing (1:SU2) (quaternion retained)=0 ∧
    pairing retained (quaternion retained)=1 := by
  constructor
  · norm_num [pairing,quaternion_one,quaternion_retained,Quaternion.inner_def,axis]
  · change ⟪quaternion retained,quaternion retained⟫_ℝ=1
    rw [real_inner_self_eq_norm_sq,norm_quaternion]
    norm_num

lemma frameInput_log_gain (n : ℕ) (s : ℝ) (h : SU2) :
    Real.log (SU2WilsonAveragedBlock.density (doubleIndex n) s (changedField n h,frameInput n))-
      Real.log (SU2WilsonAveragedBlock.density (doubleIndex n) s (1,frameInput n))=
        s*pairing h (quaternion retained) := by
  simp only [SU2WilsonAveragedBlock.density,ContinuousMap.coe_mk,frameInput_mean]
  rw [Real.log_prod (fun l _=>(rho_pos s _ _).ne'),Real.log_prod (fun l _=>(rho_pos s _ _).ne'),
    ←sum_sub_distrib]
  calc
    _=Real.log (rho s (quaternion retained) h)-Real.log (rho s (quaternion retained) 1) := by
      apply sum_eq_single (freeLink n)
      · intro e _ he
        simp only [changedField,Function.update_of_ne he,Pi.one_apply,sub_self]
      · simp
    _=_ := by rw [log_rho_eq,log_rho_eq,retained_pairings.1];ring

lemma frameInput_gain (n : ℕ) (s : ℝ) :
    SU2WilsonAveragedBlock.density (doubleIndex n) s (changedField n retained,frameInput n)=
      Real.exp s*SU2WilsonAveragedBlock.density (doubleIndex n) s (1,frameInput n) := by
  have h := frameInput_log_gain n s retained
  rw [retained_pairings.2,mul_one] at h
  have he := congrArg Real.exp h
  rw [Real.exp_sub,Real.exp_log (SU2WilsonAveragedBlock.density_pos _ _ _),
    Real.exp_log (SU2WilsonAveragedBlock.density_pos _ _ _)] at he
  exact (div_eq_iff (SU2WilsonAveragedBlock.density_pos _ _ _).ne').mp he

lemma frameProfile_gain (n : ℕ) {s : ℝ} (hs : 0≤s) :
    Real.exp (7*s/8)*frameProfile n s 1≤frameProfile n s retained := by
  have h := product_kernel_gain n hs (changedField n retained) 1
  have hm := sum_mean_changed n retained
  simp only [SU2WilsonAveragedLimit.mean_one] at hm
  rw [hm] at h
  have hp : pairing (1:SU2) ((1/8:ℝ) • (quaternion retained-1))= -1/8 := by
    norm_num [pairing,quaternion_one,quaternion_retained,Quaternion.inner_def,axis]
  rw [hp] at h
  change Real.exp _*(SU2WilsonAveragedBlock.density (doubleIndex n) s (changedField n 1,frameInput n)*
    SU2WilsonAveragedBlock.density n s (1,changedField n 1))≤
    SU2WilsonAveragedBlock.density (doubleIndex n) s (changedField n retained,frameInput n)*
      SU2WilsonAveragedBlock.density n s (1,changedField n retained)
  rw [changedField_one,frameInput_gain]
  have hh := mul_le_mul_of_nonneg_left h
    (mul_pos (Real.exp_pos s)
      (SU2WilsonAveragedBlock.density_pos (doubleIndex n) s (1,frameInput n))).le
  have he : Real.exp (7*s/8)=Real.exp s*Real.exp (s*(-1/8)) := by rw [←Real.exp_add];congr 1;ring
  have hd : Real.exp (7*s/8)*
      (SU2WilsonAveragedBlock.density (doubleIndex n) s (1,frameInput n)*
       SU2WilsonAveragedBlock.density n s (1,1))=
      (Real.exp s*SU2WilsonAveragedBlock.density (doubleIndex n) s (1,frameInput n))*
       (Real.exp (s*(-1/8))*SU2WilsonAveragedBlock.density n s (1,1)) := by rw [he];ring
  exact hd.le.trans hh

lemma frameProfile_log_modulus (n : ℕ) {s : ℝ} (hs : 0≤s) (h : SU2) :
    |Real.log (frameProfile n s h)-Real.log (frameProfile n s 1)|≤
      (5*s/4)*‖quaternion h-1‖ := by
  have hi := kernel_output_modulus (doubleIndex n) hs (frameInput n) (changedField n h) 1
  have hsum : (∑e : Link 4 (doubleIndex n),chordDistance (changedField n h e) 1)=‖quaternion h-1‖ := by
    simp [changedField,Function.update,chordDistance,ite_sub,apply_ite]
  simp only [Pi.one_apply] at hi
  rw [hsum] at hi
  have ho := changed_kernel_log_modulus n hs 1 h
  change |Real.log (SU2WilsonAveragedBlock.density (doubleIndex n) s (changedField n h,frameInput n)*
    SU2WilsonAveragedBlock.density n s (1,changedField n h))-
    Real.log (SU2WilsonAveragedBlock.density (doubleIndex n) s (changedField n 1,frameInput n)*
    SU2WilsonAveragedBlock.density n s (1,changedField n 1))|≤_
  rw [changedField_one]
  rw [Real.log_mul (SU2WilsonAveragedBlock.density_pos _ _ _).ne' (SU2WilsonAveragedBlock.density_pos _ _ _).ne',
    Real.log_mul (SU2WilsonAveragedBlock.density_pos _ _ _).ne' (SU2WilsonAveragedBlock.density_pos _ _ _).ne']
  have he : ∀a b c d : ℝ,a+b-(c+d)=(a-c)+(b-d) := by intros;ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add hi ho).trans_eq (by ring))

/-- Flat old and retained fields and a flat physical exterior do not force a quiet kernel-only center. -/
theorem frameProfile_maximizer_chord (n : ℕ) {s : ℝ} (hs : 0<s) (h : SU2)
    (hmax : ∀u,frameProfile n s u≤frameProfile n s h) : (7/10:ℝ)≤‖quaternion h-1‖ := by
  have hg := (frameProfile_gain n hs.le).trans (hmax retained)
  have hl := Real.log_le_log (mul_pos (Real.exp_pos _) (frameProfile_pos n s 1)) hg
  rw [Real.log_mul (Real.exp_ne_zero _) (frameProfile_pos n s 1).ne',Real.log_exp] at hl
  have hb := (le_abs_self (Real.log (frameProfile n s h)-Real.log (frameProfile n s 1))).trans
    (frameProfile_log_modulus n hs.le h)
  have hx : s*(7/8)≤s*((5/4)*‖quaternion h-1‖) := by nlinarith only [hl,hb]
  have hy := (mul_le_mul_iff_right₀ hs).mp hx
  linarith only [hy]

lemma changed_displacement (n : ℕ) (h : SU2) :
    displacement (1 : Field (doubleIndex n)) (changedField n h)=potential h := by
  simp [displacement,linkMove,changedField,Function.update,apply_ite,
    SU2WilsonAssembly.Periodic.potential_one]

lemma changed_action_le_potential (n : ℕ) (h : SU2) :
    SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (changedField n h)≤512*potential h := by
  have hz (p : Plaquette 4 (doubleIndex n)) : WilsonWindingEnergyAllocation.action (1 : Field (doubleIndex n)) p=0 := by
    simp [WilsonWindingEnergyAllocation.action,holonomy,SU2WilsonAssembly.Periodic.potential_one]
  have ha := sum_le_sum (s:=(univ : Finset (Plaquette 4 (doubleIndex n))))
    (fun p _=>plaquette_move (1 : Field (doubleIndex n)) (changedField n h) p)
  simp only [hz,mul_zero,zero_add,←mul_sum] at ha
  change (∑p,WilsonWindingEnergyAllocation.action (changedField n h) p)≤
    8*(∑p : Plaquette 4 (doubleIndex n),plaquetteMove (1 : Field (doubleIndex n)) (changedField n h) p) at ha
  have hm := plaquetteMove_sum_le (1 : Field (doubleIndex n)) (changedField n h)
  rw [changed_displacement] at hm
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  change (∑p,WilsonWindingEnergyAllocation.action (changedField n h) p)≤_
  linarith only [ha,hm]

lemma changed_action_bound (n : ℕ) (h : SU2) :
    SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (changedField n h)≤1024 := by
  have ha := changed_action_le_potential n h
  have hp := (potential_bounds h).2
  linarith only [ha,hp]

/-- The complete winding source and the entire one-link curvature debit
fit below the literal fixed-row penalty, with constants before all sources. -/
lemma frame_source_debit_bound {βStart β : ℝ} (hβ : 0≤β) (hβmax : β≤βStart)
    (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (h : SU2) :
    2*WilsonKineticResponse.sourceRate*β*integerEnergy j T (changedField n h)+
      βStart*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (changedField n h)/288≤
        (31/8)*βStart := by
  have hstart : 0≤βStart := hβ.trans hβmax
  have hS : 0≤SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (changedField n h) := by
    rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
    exact sum_nonneg (fun _ _=>(potential_bounds _).1)
  have hF := (integerEnergy_mono j (subset_univ T) (changedField n h)).trans
    (integerEnergy_upper j (changedField n h))
  have hσ : WilsonKineticResponse.sourceRate*integerEnergyUpper≤(1:ℝ)/8192 := by
    have h := (mul_le_mul_of_nonneg_left integerEnergyUpper_le WilsonKineticResponse.sourceRate_pos.le).trans
      sourceRate_mul_upper_le_wilson
    norm_num [SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.thermalSourceScale] at h
    exact h
  have h1 := mul_le_mul_of_nonneg_left hF WilsonKineticResponse.sourceRate_pos.le
  have h2 := mul_le_mul_of_nonneg_right hσ hS
  have hE : WilsonKineticResponse.sourceRate*integerEnergy j T (changedField n h)≤
      (1/8192)*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (changedField n h) := by
    nlinarith only [h1,h2]
  have h3 := mul_le_mul_of_nonneg_left hE hβ
  have h4 := mul_le_mul_of_nonneg_right hβmax hS
  have h5 := mul_le_mul_of_nonneg_left (changed_action_bound n h) hstart
  nlinarith only [h3,h4,h5,hstart]

lemma frame_row_ratio (s : ℝ) : rho s (quaternion retained) 1=
    Real.exp (-s)*rho s (quaternion retained) retained := by
  simp only [rho,weight,ContinuousMap.coe_mk,retained_pairings.1,retained_pairings.2,
    mul_zero,mul_one,Real.exp_zero]
  rw [←mul_div_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero]

/-- The same field-dependent normalizer remains on both sides. No
conditional partition is divided away to manufacture this price. -/
theorem frame_source_row_payment {βStart β : ℝ} (hβ : 0≤β) (hβmax : β≤βStart)
    (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (h : SU2) :
    rho (4*βStart) (quaternion retained) 1*
      Real.exp (2*WilsonKineticResponse.sourceRate*β*integerEnergy j T (changedField n h)+
        βStart*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (changedField n h)/288)≤
    rho (4*βStart) (quaternion retained) retained*Real.exp (-βStart/8) := by
  rw [frame_row_ratio]
  have he := Real.exp_le_exp.mpr (frame_source_debit_bound hβ hβmax n j T h)
  have hm := mul_le_mul_of_nonneg_left he
    (mul_nonneg (Real.exp_pos (-(4*βStart))).le
      (rho_pos (4*βStart) (quaternion retained) retained).le)
  apply hm.trans_eq
  have hp : -(4*βStart)+(31/8)*βStart= -βStart/8 := by ring
  calc
    _=rho (4*βStart) (quaternion retained) retained*Real.exp (-(4*βStart)+(31/8)*βStart) := by
      rw [Real.exp_add];ring
    _=_ := by rw [hp]

theorem exists_frameProfile_nonflat_maximizer (n : ℕ) {s : ℝ} (hs : 0<s) :
    ∃h : SU2,(∀u,frameProfile n s u≤frameProfile n s h) ∧
      (7/10:ℝ)≤‖quaternion h-1‖ := by
  obtain ⟨h,_,hm⟩ := isCompact_univ.exists_isMaxOn
    (show (Set.univ : Set SU2).Nonempty from ⟨1,Set.mem_univ _⟩)
    (frameProfile n s).continuous.continuousOn
  have hmax : ∀u,frameProfile n s u≤frameProfile n s h := fun u=>hm (Set.mem_univ u)
  exact ⟨h,hmax,frameProfile_maximizer_chord n hs h hmax⟩

theorem frameProfile_maximizer_curvature (n : ℕ) {s : ℝ} (hs : 0<s) (h : SU2)
    (hmax : ∀u,frameProfile n s u≤frameProfile n s h) :
    (49/200:ℝ)≤potential (holonomy (fun i=>changedField n h (linkAt (witnessPlaquette n) i))) := by
  rw [witness_holonomy]
  have hc := frameProfile_maximizer_chord n hs h hmax
  have hsq := (sq_le_sq₀ (by norm_num : (0:ℝ)≤7/10) (norm_nonneg (quaternion h-1))).mpr hc
  rw [norm_quaternion_sub_one_sq] at hsq
  nlinarith only [hsq]

/-- A fixed first-edge row is an actual factor of the incoming kernel. -/
def frameTreeLink (n : ℕ) : Link 4 (doubleIndex n) := blockEdge (0,0) 0

lemma changedField_frameTree (n : ℕ) (h : SU2) : changedField n h (frameTreeLink n)=1 := by
  have he : frameTreeLink n≠freeLink n := by
    intro h
    have ht := WilsonBlockGauge.isTree_first (0 : Link 4 n)
    change WilsonBlockGauge.IsTree (frameTreeLink n) at ht
    rw [h] at ht
    exact WilsonBlockGauge.not_isTree_second (0 : Link 4 n) ht
  simp only [changedField,Function.update_of_ne he,Pi.one_apply]

lemma literal_frame_row (n : ℕ) (s : ℝ) (h : SU2) :
    rho s (mean (frameInput n) (frameTreeLink n)) (changedField n h (frameTreeLink n))=
      rho s (quaternion retained) 1 := by rw [frameInput_mean,changedField_frameTree]

/-- An arbitrary positive reference remains explicit on both sides. The
right numerator replaces ONE fixed incoming row by its unit-direction peak;
that numerator/reference quotient is not set to one. -/
theorem frame_source_same_reference {βStart β : ℝ} (hβ : 0≤β) (hβmax : β≤βStart)
    (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (W : C(SU2,ℝ)) (hW : ∀h,0≤W h) (Zref : ℝ) (hZ : 0<Zref) :
    (∫h : SU2,rho (4*βStart) (quaternion retained) 1*
      Real.exp (2*WilsonKineticResponse.sourceRate*β*integerEnergy j T (changedField n h)+
        βStart*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (changedField n h)/288)*W h)/Zref≤
      Real.exp (-βStart/8)*
        ((∫h : SU2,rho (4*βStart) (quaternion retained) retained*W h)/Zref) := by
  have hp (h : SU2) : rho (4*βStart) (quaternion retained) 1*
      Real.exp (2*WilsonKineticResponse.sourceRate*β*integerEnergy j T (changedField n h)+
        βStart*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (changedField n h)/288)*W h≤
      Real.exp (-βStart/8)*(rho (4*βStart) (quaternion retained) retained*W h) := by
    exact (mul_le_mul_of_nonneg_right (frame_source_row_payment hβ hβmax n j T h) (hW h)).trans_eq (by ring)
  have hi := integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume (by fun_prop))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume (by fun_prop)) hp
  rw [integral_const_mul] at hi
  exact (div_le_div_of_nonneg_right hi hZ.le).trans_eq (by ring)

/-- Only one fixed incoming row is raised to its unit-direction peak.
Every other actual kernel factor and normalizer remains. -/
def framePeakProfile (n : ℕ) (s : ℝ) : C(SU2,ℝ) :=
  (rho s (quaternion retained) retained/rho s (quaternion retained) 1) • frameProfile n s

/-- A literal profile consumer, with an unmodified supplied reference on both
sides. The remaining peak-profile/reference ratio is explicit and unbounded. -/
theorem frame_source_profile_payment {βStart β : ℝ} (hβ : 0≤β) (hβmax : β≤βStart)
    (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (Zref : ℝ) (hZ : 0<Zref) :
    (∫h : SU2,Real.exp (2*WilsonKineticResponse.sourceRate*β*integerEnergy j T (changedField n h)+
      βStart*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (changedField n h)/288)*
        frameProfile n (4*βStart) h)/Zref≤
    Real.exp (-βStart/8)*((∫h : SU2,framePeakProfile n (4*βStart) h)/Zref) := by
  let r := rho (4*βStart) (quaternion retained) 1
  let W : C(SU2,ℝ) := r⁻¹ • frameProfile n (4*βStart)
  have hr : 0<r := rho_pos _ _ _
  have hW (h : SU2) : 0≤W h := by
    change 0≤r⁻¹*frameProfile n (4*βStart) h
    exact mul_nonneg (inv_nonneg.mpr hr.le) (frameProfile_pos n (4*βStart) h).le
  have hi := frame_source_same_reference hβ hβmax n j T W hW Zref hZ
  have he0 : (fun h : SU2=>rho (4*βStart) (quaternion retained) 1*
      Real.exp (2*WilsonKineticResponse.sourceRate*β*integerEnergy j T (changedField n h)+
        βStart*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (changedField n h)/288)*W h)=
      (fun h : SU2=>Real.exp (2*WilsonKineticResponse.sourceRate*β*integerEnergy j T (changedField n h)+
        βStart*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (changedField n h)/288)*frameProfile n (4*βStart) h) := by
    funext h
    change (r*_)*(r⁻¹*frameProfile n (4*βStart) h)= _
    field_simp [hr.ne']
  have he1 : (fun h : SU2=>rho (4*βStart) (quaternion retained) retained*W h)=
      fun h : SU2=>framePeakProfile n (4*βStart) h := by
    funext h
    change rho (4*βStart) (quaternion retained) retained*(r⁻¹*frameProfile n (4*βStart) h)=
      (rho (4*βStart) (quaternion retained) retained/r)*frameProfile n (4*βStart) h
    ring
  rw [he0,he1] at hi
  exact hi


end Mettapedia.QuantumTheory.YangMills.WilsonFlatCollarForcing
