/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonRootedCenterComparison
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalKinetic
import Mettapedia.QuantumTheory.YangMills.WilsonKernelCompletion

/-!
# Relative Wilson coercivity about a nearby rooted center

Every retained group field is allowed in the relative-cost estimate. The
canonical lift is flat on the interior plaquettes used to reconstruct rooted
noise, even when the retained field is curved. Changing the rooted center
by at most delta changes each ordered relative plaquette by at most
8 delta times its four link chords. Both reversed links are retained.
The sixteen translated paths and their original connectors are unchanged.

For beta>=0, alpha>=4 and delta<=2^(-17), the exact relative primitive cost
of `WilsonRootedCenterComparison` is at least beta*2^(-21) times the sum
of squared fine-link chords, before volume, retained field and all rooted
group fluctuations. Every original normalized kernel is retained, including
zero relative means. This is an inequality for the primitive Wilson action
and block kernel, not an estimate for an arbitrary generated prior.

At a retained field regular at p/sqrt(beta), a rooted center of size at most
C*p/sqrt(beta), with beta>=max(1,[2^115*(1+C)*p]^2), has the stronger actual
cost-minus-first-response lower bound beta*2^(-22) times squared link mass,
for 4<=alpha<=8. The first response is the actual left-link derivative.
Thus a center stationary for that group cost is a global minimum. Existence
of such a regular stationary group-cost center is not asserted here. A
minimum of the Hamiltonian including the Haar-chart Jacobian does not by
itself supply the stationarity premise.

No normalized collar entropy, generated-remainder bound, connected bad-field
activity, signed integrated reserve or nonlinear iteration is inferred.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Finset
open scoped Classical Quaternion Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonRelativeCoercivity
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedLinearization
open WilsonKernelCompletion WilsonActionTaylor SU2WilsonAveragedPaths SU2WilsonAveragedCurvature
open SU2WilsonAveragedClassical SU2WilsonAveragedKernel

lemma conjugation_chord (u v z : SU2) :
    ‖quaternion (u*z*u⁻¹)-quaternion (v*z*v⁻¹)‖≤
      2*‖quaternion u-quaternion v‖*‖quaternion z-1‖ := by
  have hu : quaternion u*quaternion u⁻¹=1:=by rw [←quaternion_mul,mul_inv_cancel,quaternion_one]
  have hv : quaternion v*quaternion v⁻¹=1:=by rw [←quaternion_mul,mul_inv_cancel,quaternion_one]
  have he : quaternion (u*z*u⁻¹)-quaternion (v*z*v⁻¹)=
      (quaternion u-quaternion v)*(quaternion z-1)*quaternion u⁻¹+
      quaternion v*(quaternion z-1)*(quaternion u⁻¹-quaternion v⁻¹) := by
    simp only [quaternion_mul]
    noncomm_ring [hu,hv]
  rw [he]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,norm_quaternion,mul_one,one_mul,inv_chord]
  ring_nf
  exact le_rfl

open WilsonCovariantEnergy (quaternion_conjugate_chord)

private lemma conjugate_pair (u z t : SU2) :
    ‖quaternion (u*z*u⁻¹)-quaternion (u*t*u⁻¹)‖=‖quaternion z-quaternion t‖ := by
  have he : quaternion (u*z*u⁻¹)-quaternion (u*t*u⁻¹)=
      quaternion u*(quaternion z-quaternion t)*quaternion u⁻¹ := by
    simp only [quaternion_mul]
    noncomm_ring
  rw [he,norm_mul,norm_mul,norm_quaternion,norm_quaternion,one_mul,mul_one]

private lemma conjugation_pair_bound (u v z t : SU2) :
    ‖quaternion (u*z*u⁻¹)-quaternion (v*t*v⁻¹)‖≤
      ‖quaternion z-quaternion t‖+2*‖quaternion u-quaternion v‖*‖quaternion t-1‖ := by
  calc
    _≤‖quaternion (u*z*u⁻¹)-quaternion (u*t*u⁻¹)‖+
        ‖quaternion (u*t*u⁻¹)-quaternion (v*t*v⁻¹)‖:=by
      have h:=norm_add_le (quaternion (u*z*u⁻¹)-quaternion (u*t*u⁻¹))
        (quaternion (u*t*u⁻¹)-quaternion (v*t*v⁻¹))
      simpa only [sub_add_sub_cancel] using h
    _≤_:=by rw [conjugate_pair];exact add_le_add le_rfl (conjugation_chord u v t)

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonAveragedRooted SU2WilsonAveragedBlock
open SU2WilsonAveragedHaarQuadratic WilsonConditionalKinetic WilsonRootedCenterComparison

def relativeCurvature {n : ℕ} (U W : Field (doubleIndex n)) : ℝ :=
  ∑p : Plaquette 4 (doubleIndex n),SU2WilsonBlockIntegration.potential
    (holonomy (fun i=>U (linkAt p i))*(holonomy (fun i=>W (linkAt p i)))⁻¹)

private lemma reference_curvature_lower {n : ℕ} (V : Field n) (U : Field (doubleIndex n)) :
    interiorAction U≤relativeCurvature U (referenceLift V) := by
  unfold interiorAction relativeCurvature
  apply sum_le_sum
  intro p _
  split_ifs with h
  · rw [interior_reference_flat V p h,inv_one,mul_one]
  · exact (SU2WilsonBlockIntegration.potential_bounds _).1

private lemma reference_relative_mean {n : ℕ} (V : Field n) (U : Field (doubleIndex n)) (l : Link 4 n) :
    average (fun i=>quaternion (path U l i*(path (referenceLift V) l i)⁻¹))=
      mean U l*quaternion (V l)⁻¹ := by
  simp only [average,path_referenceLift,quaternion_mul,←sum_mul]
  unfold mean
  change (1/16:ℝ) • ((∑i,quaternion (path U l i))*quaternion (V l)⁻¹)=_
  rw [smul_mul_assoc]

private lemma relative_inverse_change (u w v t : SU2) (h : u*w⁻¹=v*t⁻¹) :
    ‖quaternion (u⁻¹*(w⁻¹)⁻¹)-quaternion (v⁻¹*(t⁻¹)⁻¹)‖≤
      2*‖quaternion w-quaternion t‖*‖quaternion u-quaternion w‖ := by
  have he : u⁻¹*(w⁻¹)⁻¹=w⁻¹*(u*w⁻¹)⁻¹*(w⁻¹)⁻¹:=by group
  have hf : v⁻¹*(t⁻¹)⁻¹=t⁻¹*(v*t⁻¹)⁻¹*(t⁻¹)⁻¹:=by group
  rw [he,hf,←h]
  have hh:=conjugation_chord w⁻¹ t⁻¹ (u*w⁻¹)⁻¹
  rw [inv_chord] at hh
  have hn : ‖quaternion (u*w⁻¹)⁻¹-1‖=‖quaternion u-quaternion w‖:=by
    simpa only [inv_one,quaternion_one,norm_relative_chord] using inv_chord (u*w⁻¹) 1
  rw [hn] at hh
  exact hh

private lemma prefix_background {δ : ℝ} (hδ : 0≤δ) (w t : Fin 4→SU2)
    (h : ∀i,‖quaternion (w i)-quaternion (t i)‖≤δ) (i : Fin 4) :
    ‖quaternion (loopPrefix w i)-quaternion (loopPrefix t i)‖≤3*δ := by
  have h01:=mul_chord_le (w 0) (t 0) (w 1) (t 1)
  have h012:=mul_chord_le (w 0*w 1) (t 0*t 1) (w 2) (t 2)
  fin_cases i
  · change ‖quaternion 1-quaternion 1‖≤3*δ
    simp only [sub_self,norm_zero];positivity
  · change ‖quaternion (w 0)-quaternion (t 0)‖≤3*δ
    linarith only [h 0,hδ]
  · change ‖quaternion (w 0*w 1)-quaternion (t 0*t 1)‖≤3*δ
    linarith only [h 0,h 1,hδ,h01]
  · change ‖quaternion (w 0*w 1*w 2)-quaternion (t 0*t 1*t 2)‖≤3*δ
    linarith only [h 0,h 1,h 2,hδ,h01,h012]

lemma plaquette_background {δ : ℝ} (hδ : 0≤δ) (u w v t : Fin 4→SU2)
    (hrel : ∀i,u i*(w i)⁻¹=v i*(t i)⁻¹)
    (hbg : ∀i,‖quaternion (w i)-quaternion (t i)‖≤δ) :
    ‖quaternion (holonomy u*(holonomy w)⁻¹)-quaternion (holonomy v*(holonomy t)⁻¹)‖≤
      8*δ*(∑i,‖quaternion (u i)-quaternion (w i)‖) := by
  let a:=alignedFactors (orientedLinks u) (orientedLinks w)
  let b:=alignedFactors (orientedLinks v) (orientedLinks t)
  have ho (i : Fin 4) : ‖quaternion (orientedLinks w i)-quaternion (orientedLinks t i)‖≤δ:=by
    rw [orientedLinks_chord]
    exact hbg i
  have hr (i : Fin 4) :
      ‖quaternion (orientedLinks u i*(orientedLinks w i)⁻¹)-
        quaternion (orientedLinks v i*(orientedLinks t i)⁻¹)‖≤
          2*δ*‖quaternion (u i)-quaternion (w i)‖ := by
    have hp (i : Fin 4) : ‖quaternion (u i*(w i)⁻¹)-quaternion (v i*(t i)⁻¹)‖=0:=by
      rw [hrel i,sub_self,norm_zero]
    have hi (i : Fin 4):=relative_inverse_change (u i) (w i) (v i) (t i) (hrel i)
    have hb (i : Fin 4):=mul_le_mul_of_nonneg_right (hbg i)
      (show 0≤2*‖quaternion (u i)-quaternion (w i)‖ by positivity)
    fin_cases i
    all_goals dsimp [orientedLinks]
    · rw [hp];positivity
    · rw [hp];positivity
    · nlinarith only [hi 2,hb 2]
    · nlinarith only [hi 3,hb 3]
  have hab (i : Fin 4) : ‖quaternion (a i)-quaternion (b i)‖≤
      8*δ*‖quaternion (u i)-quaternion (w i)‖ := by
    have hc:=conjugation_pair_bound (loopPrefix (orientedLinks w) i)
      (loopPrefix (orientedLinks t) i)
      (orientedLinks u i*(orientedLinks w i)⁻¹)
      (orientedLinks v i*(orientedLinks t i)⁻¹)
    rw [norm_relative_chord,orientedLinks_chord] at hc
    have hn : ‖quaternion (v i)-quaternion (t i)‖=‖quaternion (u i)-quaternion (w i)‖:=by
      rw [←norm_relative_chord,←hrel, norm_relative_chord]
    rw [hn] at hc
    have hm:=mul_le_mul_of_nonneg_right (prefix_background hδ (orientedLinks w)
      (orientedLinks t) ho i) (show 0≤2*‖quaternion (u i)-quaternion (w i)‖ by positivity)
    change ‖quaternion (a i)-quaternion (b i)‖≤_
    change ‖quaternion (a i)-quaternion (b i)‖≤_ at hc
    nlinarith only [hc,hr i,hm]
  have he (x y : Fin 4→SU2) :
      product4 (fun i=>quaternion (alignedFactors (orientedLinks x) (orientedLinks y) i))=
        quaternion (holonomy x*(holonomy y)⁻¹) := by
    rw [product4,←quaternion_mul,←quaternion_mul,←quaternion_mul,alignedFactors_product]
    rfl
  rw [←he u w,←he v t]
  have hh:=norm_product4_sub_le (fun i=>quaternion (a i)) (fun i=>quaternion (b i))
    (fun _=>(norm_quaternion _).le) (fun _=>(norm_quaternion _).le)
  exact hh.trans ((sum_le_sum (fun i _=>hab i)).trans_eq (by rw [←mul_sum]))

open SU2WilsonAveragedHaarFrames SU2WilsonBlockIntegration SU2WilsonAveragedEntropy

private lemma extendNoise_mul (n : ℕ) (u w : RootConfig n) :
    extendNoise n (u*w)=extendNoise n u*extendNoise n w := by
  funext e
  obtain ⟨x,rfl⟩:=(blockIndexEquiv 4 n).surjective e
  rcases x with (i|i)|j
  all_goals simp only [Pi.mul_apply,extendNoise_index]
  all_goals (try split_ifs) <;> simp_all

private lemma extendNoise_inv (n : ℕ) (u : RootConfig n) :
    extendNoise n u⁻¹=(extendNoise n u)⁻¹ := by
  funext e
  obtain ⟨x,rfl⟩:=(blockIndexEquiv 4 n).surjective e
  rcases x with (i|i)|j
  all_goals simp only [Pi.inv_apply,extendNoise_index]
  all_goals (try split_ifs) <;> simp_all

lemma rooted_relative (n : ℕ) (V : Field n) (u w : RootConfig n)
    (e : Link 4 (doubleIndex n)) :
    rootedSection n V u e*(rootedSection n V w e)⁻¹=
      rootedSection n V (u*w⁻¹) e*(referenceLift V e)⁻¹ := by
  simp only [rootedSection_eq_extendNoise,extendNoise_mul,extendNoise_inv,
    Pi.mul_apply,Pi.inv_apply]
  group

lemma rooted_relative_mass (n : ℕ) (V : Field n) (u w : RootConfig n) :
    (∑e : Link 4 (doubleIndex n),‖quaternion (rootedSection n V u e)-
      quaternion (rootedSection n V w e)‖^2)=
        2*rootedDistance V (rootedSection n V (u*w⁻¹)) := by
  unfold rootedDistance
  rw [show gaugeFix (rootedSection n V (u*w⁻¹))=rootedSection n V (u*w⁻¹) from
    SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField _ _ _]
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  have h:=norm_quaternion_sub_one_sq (rootedSection n V u e*(rootedSection n V w e)⁻¹)
  rw [norm_relative_chord,rooted_relative] at h
  exact h

private lemma potential_chord_bound (a b : SU2) :
    potential a≤2*potential b+‖quaternion a-quaternion b‖^2 := by
  have hn : ‖quaternion a-1‖≤‖quaternion a-quaternion b‖+‖quaternion b-1‖:=by
    simpa only [sub_add_sub_cancel] using
      norm_add_le (quaternion a-quaternion b) (quaternion b-1)
  have hs:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hn
  have ha:=norm_quaternion_sub_one_sq a
  have hb:=norm_quaternion_sub_one_sq b
  nlinarith only [hs,ha,hb,sq_nonneg (‖quaternion a-quaternion b‖-‖quaternion b-1‖)]

private lemma pair_background {δ : ℝ} (hδ : 0≤δ) (u w v t : Fin 2→SU2)
    (hrel : ∀i,u i*(w i)⁻¹=v i*(t i)⁻¹)
    (hbg : ∀i,‖quaternion (w i)-quaternion (t i)‖≤δ) :
    ‖quaternion ((u 0*u 1)*(w 0*w 1)⁻¹)-
      quaternion ((v 0*v 1)*(t 0*t 1)⁻¹)‖≤
        4*δ*(‖quaternion (u 0)-quaternion (w 0)‖+
          ‖quaternion (u 1)-quaternion (w 1)‖) := by
  have hu : (u 0*u 1)*(w 0*w 1)⁻¹=
      (u 0*(w 0)⁻¹)*(w 0*(u 1*(w 1)⁻¹)*(w 0)⁻¹):=by group
  have hv : (v 0*v 1)*(t 0*t 1)⁻¹=
      (v 0*(t 0)⁻¹)*(t 0*(v 1*(t 1)⁻¹)*(t 0)⁻¹):=by group
  rw [hu,hv,←hrel 0,←hrel 1]
  have h:=mul_chord_le (u 0*(w 0)⁻¹) (u 0*(w 0)⁻¹)
    (w 0*(u 1*(w 1)⁻¹)*(w 0)⁻¹) (t 0*(u 1*(w 1)⁻¹)*(t 0)⁻¹)
  simp only [sub_self,norm_zero,zero_add] at h
  have hc:=conjugation_chord (w 0) (t 0) (u 1*(w 1)⁻¹)
  rw [norm_relative_chord] at hc
  have hm:=mul_le_mul_of_nonneg_right (hbg 0)
    (show 0≤2*‖quaternion (u 1)-quaternion (w 1)‖ by positivity)
  nlinarith only [h,hc,hm,hδ,norm_nonneg (quaternion (u 0)-quaternion (w 0)),
    norm_nonneg (quaternion (u 1)-quaternion (w 1))]

lemma curvature_background {n : ℕ} {δ : ℝ} (hδ : 0≤δ)
    (U W U₀ W₀ : Field n)
    (hrel : ∀e,U e*(W e)⁻¹=U₀ e*(W₀ e)⁻¹)
    (hbg : ∀e,‖quaternion (W e)-quaternion (W₀ e)‖≤δ) :
    (∑p : Plaquette 4 n,potential (holonomy (fun i=>U₀ (linkAt p i))*
      (holonomy (fun i=>W₀ (linkAt p i)))⁻¹))≤
      2*(∑p : Plaquette 4 n,potential (holonomy (fun i=>U (linkAt p i))*
        (holonomy (fun i=>W (linkAt p i)))⁻¹))+
      6144*δ^2*(∑e : Link 4 n,‖quaternion (U e)-quaternion (W e)‖^2) := by
  have hp (p : Plaquette 4 n) :
      potential (holonomy (fun i=>U₀ (linkAt p i))*(holonomy (fun i=>W₀ (linkAt p i)))⁻¹)≤
        2*potential (holonomy (fun i=>U (linkAt p i))*(holonomy (fun i=>W (linkAt p i)))⁻¹)+
          1024*δ^2*(∑i : Fin 4,‖quaternion (U (linkAt p i))-quaternion (W (linkAt p i))‖^2) := by
    have he:=plaquette_background hδ (fun i=>U (linkAt p i)) (fun i=>W (linkAt p i))
      (fun i=>U₀ (linkAt p i)) (fun i=>W₀ (linkAt p i)) (fun i=>hrel _) (fun i=>hbg _)
    have hs:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr he
    have hc:=sq_sum_le_card_mul_sum_sq (s:=univ)
      (f:=fun i : Fin 4=>‖quaternion (U (linkAt p i))-quaternion (W (linkAt p i))‖)
    norm_num only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at hc
    have hm:=mul_le_mul_of_nonneg_left hc (show 0≤256*δ^2 by positivity)
    have hpot:=potential_chord_bound
      (holonomy (fun i=>U₀ (linkAt p i))*(holonomy (fun i=>W₀ (linkAt p i)))⁻¹)
      (holonomy (fun i=>U (linkAt p i))*(holonomy (fun i=>W (linkAt p i)))⁻¹)
    rw [norm_sub_rev] at hpot
    nlinarith only [hs,hm,hpot]
  have hh:=sum_le_sum (s:=univ) (fun p (_ : p∈(univ : Finset (Plaquette 4 n)))=>hp p)
  simp only [sum_add_distrib,←mul_sum] at hh
  rw [sum_linkAt_total (fun e : Link 4 n=>‖quaternion (U e)-quaternion (W e)‖^2)] at hh
  exact hh.trans_eq (by ring)

private lemma potential_average (P : PathIndex→SU2) (a : SU2) :
    (1/16:ℝ)*(∑i,potential (P i*a⁻¹))=1-pairing a (average (fun i=>quaternion (P i))) := by
  simp only [average,pairing,inner_smul_right,inner_sum]
  change _=1-(1/16:ℝ)*(∑i,pairing a (quaternion (P i)))
  simp only [pairing_quaternion,sum_sub_distrib,sum_const,card_univ,
    PathIndex,MaxwellAveragedBlock.Cell,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

private lemma potential_average_compare (P Q : PathIndex→SU2) (a : SU2) :
    1-pairing a (average (fun i=>quaternion (Q i)))≤
      2*(1-pairing a (average (fun i=>quaternion (P i))))+
        (1/16:ℝ)*(∑i,‖quaternion (P i)-quaternion (Q i)‖^2) := by
  rw [←potential_average,←potential_average]
  have hh:=sum_le_sum (fun i (_ : i∈(univ : Finset PathIndex))=>
    potential_chord_bound (Q i*a⁻¹) (P i*a⁻¹))
  simp only [mul_right_chord,norm_sub_rev,sum_add_distrib,←mul_sum] at hh
  nlinarith only [hh]

private lemma soft_average_compare (P Q : PathIndex→SU2) (a : SU2) :
    ‖average (fun i=>quaternion (Q i))‖-pairing 1 (average (fun i=>quaternion (Q i)))≤
      2*(‖average (fun i=>quaternion (P i))‖-pairing 1 (average (fun i=>quaternion (P i))))+
      4*(1-pairing a (average (fun i=>quaternion (Q i))))+
      (3/16:ℝ)*(∑i,‖quaternion (P i)-quaternion (Q i)‖^2) := by
  have hn:=norm_average_le_one (fun i=>quaternion (Q i)) (fun _=>(norm_quaternion _).le)
  have hP:=(abs_le.mp (abs_pairing_le a (average (fun i=>quaternion (P i))))).2
  have h0:=potential_average_compare P Q 1
  have h1:=potential_average_compare Q P a
  simp only [norm_sub_rev] at h1
  linarith only [hn,hP,h0,h1]

def relativePath {n : ℕ} (U W : Field (doubleIndex n)) (l : Link 4 n) (i : PathIndex) : SU2 :=
  path U l i*(path W l i)⁻¹

def relativeSoft {n : ℕ} (U W : Field (doubleIndex n)) : ℝ :=
  ∑l : Link 4 n,(‖average (fun i=>quaternion (relativePath U W l i))‖-
    pairing 1 (average (fun i=>quaternion (relativePath U W l i))))

lemma relativeSoft_nonneg {n : ℕ} (U W : Field (doubleIndex n)) :
    0≤relativeSoft U W := by
  apply sum_nonneg
  intro l _
  have h:=(abs_le.mp (abs_pairing_le 1 (average (fun i=>quaternion (relativePath U W l i))))).2
  linarith only [h]

lemma relative_primitive_lower {n : ℕ} {β α : ℝ} (hβ : 0≤β) (hα : 0≤α)
    (U W : Field (doubleIndex n)) :
    β*(relativeCurvature U W+α*relativeSoft U W)≤relativePrimitiveCost β (α*β) U W := by
  have hK:=sum_le_sum (s:=univ) (fun l (_ : l∈(univ : Finset (Link 4 n)))=>
    relativeKernelCost_ge (mul_nonneg hα hβ)
      (norm_average_le_one (fun i=>quaternion (relativePath U W l i)) (fun _=>(norm_quaternion _).le)) 1)
  have hz : relativeKernelCost (α*β) 1 1=0:=by unfold relativeKernelCost;ring
  simp only [←mul_sum] at hK
  simp only [relativePrimitiveCost,hz,sub_zero]
  change _≤β*relativeCurvature U W+_
  change (α*β)*relativeSoft U W≤_ at hK
  dsimp only [relativePath] at hK
  nlinarith only [hK]

private lemma gaugeFix_rootedSection (n : ℕ) (V : Field n) (u : RootConfig n) :
    gaugeFix (rootedSection n V u)=rootedSection n V u :=
  SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField _ _ _

private lemma blockField_rootedSection (n : ℕ) (V : Field n) (u : RootConfig n) (l : Link 4 n) :
    blockField (rootedSection n V u) l=u (.inl l)*V l := by
  have h:=SU2WilsonAssembly.ScaleTwo.TreeGauge.block_sectionField n
    ((fun l=>u (.inl l))*V) ((fun j=>u (.inr j))*SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n V)
  exact congrFun h l

private lemma rooted_path_error {n : ℕ} {δ : ℝ} (hδ : 0≤δ) (V : Field n) (u w : RootConfig n)
    (hW : ∀e,‖quaternion (rootedSection n V w e)-quaternion (referenceLift V e)‖≤δ)
    (l : Link 4 n) (i : PathIndex) :
    ‖quaternion (relativePath (rootedSection n V u) (rootedSection n V w) l i)-
      quaternion (relativePath (rootedSection n V (u*w⁻¹)) (referenceLift V) l i)‖≤
        4*δ*(‖quaternion (rootedSection n V u (MaxwellAveragedBlock.cellPoint l.1 i,l.2))-
          quaternion (rootedSection n V w (MaxwellAveragedBlock.cellPoint l.1 i,l.2))‖+
          ‖quaternion (rootedSection n V u (MaxwellAveragedBlock.cellPoint l.1 i+step l.2,l.2))-
          quaternion (rootedSection n V w (MaxwellAveragedBlock.cellPoint l.1 i+step l.2,l.2))‖) := by
  let e : Fin 2→Link 4 (doubleIndex n):=![
    (MaxwellAveragedBlock.cellPoint l.1 i,l.2),
    (MaxwellAveragedBlock.cellPoint l.1 i+step l.2,l.2)]
  have hh:=pair_background hδ (fun k=>rootedSection n V u (e k))
    (fun k=>rootedSection n V w (e k)) (fun k=>rootedSection n V (u*w⁻¹) (e k))
    (fun k=>referenceLift V (e k)) (fun k=>rooted_relative n V u w (e k)) (fun k=>hW (e k))
  simp only [relativePath,path_eq_gaugeFix_pair,gaugeFix_rootedSection,gaugeFix_referenceLift]
  exact hh

lemma rooted_path_error_sum {n : ℕ} {δ : ℝ} (hδ : 0≤δ) (V : Field n) (u w : RootConfig n)
    (hW : ∀e,‖quaternion (rootedSection n V w e)-quaternion (referenceLift V e)‖≤δ) :
    (1/16:ℝ)*(∑l : Link 4 n,∑i : PathIndex,
      ‖quaternion (relativePath (rootedSection n V u) (rootedSection n V w) l i)-
        quaternion (relativePath (rootedSection n V (u*w⁻¹)) (referenceLift V) l i)‖^2)≤
      4*δ^2*(∑e : Link 4 (doubleIndex n),‖quaternion (rootedSection n V u e)-
        quaternion (rootedSection n V w e)‖^2) := by
  let a (e : Link 4 (doubleIndex n)):=‖quaternion (rootedSection n V u e)-
    quaternion (rootedSection n V w e)‖
  have hp (l : Link 4 n) (i : PathIndex) :
      ‖quaternion (relativePath (rootedSection n V u) (rootedSection n V w) l i)-
        quaternion (relativePath (rootedSection n V (u*w⁻¹)) (referenceLift V) l i)‖^2≤
      32*δ^2*(a (MaxwellAveragedBlock.cellPoint l.1 i,l.2)^2+
        a (MaxwellAveragedBlock.cellPoint l.1 i+step l.2,l.2)^2) := by
    have hh:=rooted_path_error hδ V u w hW l i
    have hs:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hh
    have he:=sq_nonneg (a (MaxwellAveragedBlock.cellPoint l.1 i,l.2)-
      a (MaxwellAveragedBlock.cellPoint l.1 i+step l.2,l.2))
    dsimp only [a] at he ⊢
    nlinarith only [hs,mul_nonneg (sq_nonneg δ) he]
  have hh:=sum_le_sum (s:=univ) (fun l (_ : l∈(univ : Finset (Link 4 n)))=>
    sum_le_sum (s:=univ) (fun i (_ : i∈(univ : Finset PathIndex))=>hp l i))
  simp only [←mul_sum] at hh
  rw [sum_cells_pair n (fun e=>a e^2)] at hh
  dsimp only [a] at hh
  nlinarith only [hh]

private lemma relative_anchor_defect {n : ℕ} (V : Field n) (U : Field (doubleIndex n))
    (l : Link 4 n) :
    1-pairing (blockField U l*(V l)⁻¹)
      (average (fun i=>quaternion (relativePath U (referenceLift V) l i)))=meanDefect U l := by
  rw [←potential_average,meanDefect_eq]
  apply congrArg (fun x : ℝ=>(1/16:ℝ)*x)
  apply sum_congr rfl
  intro i _
  unfold relativePath
  rw [path_referenceLift]
  apply congrArg SU2WilsonBlockIntegration.potential
  group

private lemma pairing_relative_frame (v : SU2) (q : ℍ) :
    pairing 1 (q*quaternion v⁻¹)=pairing v q := by
  have h:=(frame 1 v).inner_map_map (quaternion v) q
  have hv : frame 1 v (quaternion v)=quaternion 1 :=by
    rw [frame_quaternion];congr 1;group
  rw [hv] at h
  simpa only [pairing,frame_apply,quaternion_one,one_mul] using h

private lemma relativeSoft_reference {n : ℕ} (V : Field n) (U : Field (doubleIndex n)) :
    relativeSoft U (referenceLift V)=softPenalty V U := by
  unfold relativeSoft softPenalty
  apply sum_congr rfl
  intro l _
  simp only [relativePath,reference_relative_mean,norm_mul,norm_quaternion,mul_one,
    pairing_relative_frame]

lemma rooted_soft_background {n : ℕ} {δ : ℝ} (hδ : 0≤δ) (V : Field n) (u w : RootConfig n)
    (hW : ∀e,‖quaternion (rootedSection n V w e)-quaternion (referenceLift V e)‖≤δ) :
    softPenalty V (rootedSection n V (u*w⁻¹))≤
      2*relativeSoft (rootedSection n V u) (rootedSection n V w)+
      4096*interiorAction (rootedSection n V (u*w⁻¹))+
      12*δ^2*(∑e : Link 4 (doubleIndex n),‖quaternion (rootedSection n V u e)-
        quaternion (rootedSection n V w e)‖^2) := by
  let U₀:=rootedSection n V (u*w⁻¹)
  have hp (l : Link 4 n):=soft_average_compare
    (relativePath (rootedSection n V u) (rootedSection n V w) l)
    (relativePath U₀ (referenceLift V) l) (blockField U₀ l*(V l)⁻¹)
  simp only [relative_anchor_defect] at hp
  have hh:=sum_le_sum (s:=univ) (fun l (_ : l∈(univ : Finset (Link 4 n)))=>hp l)
  simp only [sum_add_distrib,←mul_sum] at hh
  change relativeSoft U₀ (referenceLift V)≤
    2*relativeSoft (rootedSection n V u) (rootedSection n V w)+4*(∑l,meanDefect U₀ l)+_ at hh
  rw [relativeSoft_reference] at hh
  have hd:=sum_meanDefect_interior_le U₀
  have he:=rooted_path_error_sum hδ V u w hW
  dsimp only [U₀] at hh hd
  linarith only [hh,hd,he]

lemma relativeCurvature_nonneg {n : ℕ} (U W : Field (doubleIndex n)) :
    0≤relativeCurvature U W := sum_nonneg (fun _ _=>(potential_bounds _).1)

/-- A full-group relative barrier; no regularity condition is put on the fluctuating field. -/
theorem rooted_relative_coercivity {n : ℕ} {β α δ : ℝ} (hβ : 0≤β) (hα : 4≤α)
    (hδ0 : 0≤δ) (hδ : δ≤1/131072) (V : Field n) (u w : RootConfig n)
    (hW : ∀e,‖quaternion (rootedSection n V w e)-quaternion (referenceLift V e)‖≤δ) :
    (β/(2:ℝ)^21)*(∑e : Link 4 (doubleIndex n),‖quaternion (rootedSection n V u e)-
      quaternion (rootedSection n V w e)‖^2)≤
        relativePrimitiveCost β (α*β) (rootedSection n V u) (rootedSection n V w) := by
  let U:=rootedSection n V u
  let W:=rootedSection n V w
  let U₀:=rootedSection n V (u*w⁻¹)
  let D:=∑e : Link 4 (doubleIndex n),‖quaternion (U e)-quaternion (W e)‖^2
  have hD : 0≤D:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hmass:=rooted_relative_mass n V u w
  have hr:=rootedDistance_le_interior V U₀
  have hc:=(reference_curvature_lower V U₀).trans
    (curvature_background hδ0 U W U₀ (referenceLift V) (rooted_relative n V u w) hW)
  have hs:=rooted_soft_background hδ0 V u w hW
  change D=2*rootedDistance V U₀ at hmass
  change interiorAction U₀≤2*relativeCurvature U W+6144*δ^2*D at hc
  change softPenalty V U₀≤2*relativeSoft U W+4096*interiorAction U₀+12*δ^2*D at hs
  have hδ2 : δ^2≤(1/131072:ℝ)^2:=(sq_le_sq₀ hδ0 (by norm_num)).mpr hδ
  have hrem:=mul_le_mul_of_nonneg_right hδ2 (show 0≤2415919872*D by positivity)
  have hcontrol : D/2≤786432*relativeCurvature U W+128*relativeSoft U W:=by
    nlinarith only [hmass,hr,hc,hs,hrem,hD]
  have hα0 : 0≤α:=by linarith only [hα]
  have hE:=relativeCurvature_nonneg U W
  have hS:=relativeSoft_nonneg U W
  have hαS:=mul_le_mul_of_nonneg_right hα hS
  have hcontrol' : D/(2:ℝ)^21≤relativeCurvature U W+α*relativeSoft U W:=by
    nlinarith only [hcontrol,hE,hS,hαS]
  have hm:=mul_le_mul_of_nonneg_left hcontrol' hβ
  have hl:=relative_primitive_lower hβ hα0 U W
  change (β/(2:ℝ)^21)*D≤_
  nlinarith only [hm,hl]

/-- The cost minus its actual first response has a whole-group quadratic lower bound. -/
theorem primitive_thermal_lower {n : ℕ} {β α p C : ℝ}
    (hβ : 1≤β) (hα : 4≤α) (hα8 : α≤8) (hp : 0≤p) (hC : 0≤C)
    (hlarge : ((2:ℝ)^115*(1+C)*p)^2≤β) (V : Field n)
    (hV : WilsonCovariantCommutator.Regular V (p/Real.sqrt β))
    (b : Tangent n) (hb : ‖b‖≤C*(p/Real.sqrt β)) (u : RootConfig n) :
    (β/(2:ℝ)^22)*(∑e : Link 4 (doubleIndex n),‖quaternion (rootedSection n V u e)-
      quaternion (rootedChart n V b e)‖^2)≤
      jointCost β α V (rootedSection n V u)-jointCost β α V (rootedChart n V b)-
        primitiveFirstResponse β (α*β) (rootedSection n V u) (rootedChart n V b) V := by
  have hβ0 : 0<β:=by linarith only [hβ]
  have hr : 0<Real.sqrt β:=Real.sqrt_pos.mpr hβ0
  have hB : (2:ℝ)^115*(1+C)*p≤Real.sqrt β:=by
    apply (sq_le_sq₀ (by positivity) hr.le).mp
    rw [Real.sq_sqrt hβ0.le]
    exact hlarge
  have hCp:=mul_nonneg hC hp
  have h32 : (32*C*p)^2≤β:=by
    have hle : 32*C*p≤(2:ℝ)^115*(1+C)*p:=by nlinarith only [hp,hCp]
    exact ((sq_le_sq₀ (by positivity) (by positivity)).mpr hle).trans hlarge
  have hb' : ‖b‖≤(1/131072:ℝ):=hb.trans (by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hr).mpr
    nlinarith only [hB,hp,hCp])
  have hc : (2:ℝ)^92*(1+C)*p/Real.sqrt β≤1/(2:ℝ)^23:=by
    apply (div_le_iff₀ hr).mpr
    nlinarith only [hB]
  have hα0 : 0≤α:=by linarith only [hα]
  have hco:=rooted_relative_coercivity hβ0.le hα (norm_nonneg b) hb' V u
    (fun i=>expChart (b i)) (fun e=>by
      change ‖quaternion (rootedChart n V b e)-quaternion (referenceLift V e)‖≤‖b‖
      have hh:=rooted_link_chord n V b 0 e
      simpa only [rootedChart_zero,sub_zero] using hh)
  have he:=primitive_thermal_comparison hβ hα0 hα8 hp hC h32
    (rootedSection n V u) V hV b hb
  let D:=∑e : Link 4 (doubleIndex n),‖quaternion (rootedSection n V u e)-
    quaternion (rootedChart n V b e)‖^2
  have hD : 0≤D:=sum_nonneg (fun _ _=>sq_nonneg _)
  change (β/(2:ℝ)^21)*D≤relativePrimitiveCost β (α*β)
    (rootedSection n V u) (rootedChart n V b) at hco
  rw [←mul_sum] at he
  change |jointCost β α V (rootedSection n V u)-jointCost β α V (rootedChart n V b)-
    primitiveFirstResponse β (α*β) (rootedSection n V u) (rootedChart n V b) V-
    relativePrimitiveCost β (α*β) (rootedSection n V u) (rootedChart n V b)|≤
      ((2:ℝ)^92*(1+C)*p/Real.sqrt β)*(β*D) at he
  have hm:=mul_le_mul_of_nonneg_right hc (mul_nonneg hβ0.le hD)
  change (β/(2:ℝ)^22)*D≤_
  nlinarith only [(abs_le.mp he).1,hco,hm,mul_nonneg hβ0.le hD]

/-- Group-cost stationarity, separately from any Haar-coordinate Hamiltonian. -/
theorem primitive_stationary_minimum {n : ℕ} {β α p C : ℝ}
    (hβ : 1≤β) (hα : 4≤α) (hα8 : α≤8) (hp : 0≤p) (hC : 0≤C)
    (hlarge : ((2:ℝ)^115*(1+C)*p)^2≤β) (V : Field n)
    (hV : WilsonCovariantCommutator.Regular V (p/Real.sqrt β))
    (b : Tangent n) (hb : ‖b‖≤C*(p/Real.sqrt β))
    (hstationary : ∀ A : Link 4 (doubleIndex n)→ℍ, (∀e,(A e).re=0)→
      deriv (fun t=>jointCost β α V
        (WilsonFlatKineticComparison.leftVariation (rootedChart n V b) A t)) 0=0)
    (u : RootConfig n) :
    (β/(2:ℝ)^22)*(∑e : Link 4 (doubleIndex n),‖quaternion (rootedSection n V u e)-
      quaternion (rootedChart n V b e)‖^2)≤
      jointCost β α V (rootedSection n V u)-jointCost β α V (rootedChart n V b) := by
  have hs:=hstationary (fun e=>relativeScore (rootedSection n V u e) (rootedChart n V b e))
    (fun e=>relativeScore_re _ _)
  rw [(hasDerivAt_primitiveFirstResponse β α (rootedSection n V u) (rootedChart n V b) V).deriv] at hs
  have hh:=primitive_thermal_lower hβ hα hα8 hp hC hlarge V hV b hb u
  rw [hs,sub_zero] at hh
  exact hh

end Mettapedia.QuantumTheory.YangMills.WilsonRelativeCoercivity
