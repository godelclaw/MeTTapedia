/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonKernelGaugeOrbit
import Mettapedia.QuantumTheory.YangMills.WilsonGeneratedCurvature

/-!
# Incoming gauge integration and a relative path-mean response

Integrating the older gauge at one output vertex combines the eight incident
rows into one quaternion Haar integral. The radial normalizers remain in the
integration over the older field. A variation of one outgoing edge changes
just one term of that combined quaternion. This separates its exact angular
response from the remaining covariance of the older orbit averages.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Finset MeasureTheory Filter
open scoped Classical Quaternion Topology InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonIncomingGaugeResponse

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates
open SU2WilsonBlockPilot (SU2)
open SU2WilsonAveragedBlock SU2WilsonAveragedKernel SU2WilsonAveragedPaths
open SU2WilsonAveragedClassical SU2WilsonAveragedHessian SU2WilsonAveragedNormalizerHessian
open SU2WilsonAveragedNormalizer (radialMean_scale)
open SU2WilsonAveragedThermalResponse (radialMean_nonneg)
open WilsonBlockElimination
open WilsonKernelGaugeOrbit (regionGauge liftedRegion boundaryCenterRow noBoth_singleton)
open WilsonKernelOutputResponse (Frame flow flow_zero quaternion_flow generator)
open SU2WilsonAveragedLinearization (quaternion_inv_star)

private lemma pairing_inverse (g : SU2) (q : ℍ) :
    pairing g⁻¹ q=pairing g (star q) := by
  simp only [pairing_eq_re,quaternion_inv_star,star_star,Quaternion.re_mul,
    Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star]
  ring

private lemma pairing_of_region {n : ℕ} (x : Site 4 n) (V : Field n)
    (M : Link 4 n→ℍ) (g : SU2) (l : Link 4 n) :
    pairing (gaugeAct (regionGauge {x} g) V l) (M l)-pairing (V l) (M l)=
      pairing g (boundaryCenterRow {x} V M l)-pairing 1 (boundaryCenterRow {x} V M l) := by
  by_cases hl : l.1∈({x}:Set (Site 4 n))
  · have hr := noBoth_singleton x l hl
    have he (h : SU2) :
        pairing (h*V l) (M l)=pairing h (M l*quaternion (V l)⁻¹) := by
      have hh := pairing_frame (1:SU2) ((V l)⁻¹) h (M l*quaternion (V l)⁻¹)
      simpa only [frame_apply,inv_inv,one_mul,quaternion_one,←quaternion_mul,
        mul_assoc,inv_mul_cancel,mul_one] using hh
    have hb : pairing (V l) (M l)=pairing 1 (M l*quaternion (V l)⁻¹) := by
      simpa only [one_mul] using he 1
    simp only [gaugeAct,regionGauge,hl,hr,boundaryCenterRow,ite_true,ite_false,
      inv_one,mul_one,he,hb]
  · by_cases hr : l.1+step l.2∈({x}:Set (Site 4 n))
    · have he (h : SU2) :
          pairing (V l*h⁻¹) (M l)=pairing h (star (quaternion (V l)⁻¹*M l)) := by
        have hh := pairing_frame (V l) (1:SU2) h⁻¹ (quaternion (V l)⁻¹*M l)
        rw [←pairing_inverse]
        simpa only [frame_apply,one_mul,inv_one,mul_one,quaternion_one,←quaternion_mul,
          ←mul_assoc,mul_inv_cancel] using hh
      have hb : pairing (V l) (M l)=pairing 1 (star (quaternion (V l)⁻¹*M l)) := by
        simpa only [inv_one,mul_one] using he 1
      simp only [gaugeAct,regionGauge,hl,hr,boundaryCenterRow,ite_true,ite_false,one_mul,he,hb]
    · simp [gaugeAct,regionGauge,hl,hr,boundaryCenterRow,pairing]

/-- Oriented aggregate of the rows incident to one output vertex. -/
def center {n : ℕ} (x : Site 4 n) (V : Field n) (X : Field (doubleIndex n)) : ℍ :=
  ∑l, boundaryCenterRow {x} V (mean X) l

private lemma pairing_sum {ι : Type*} [Fintype ι] (g : SU2) (q : ι→ℍ) :
    pairing g (∑i,q i)=∑i,pairing g (q i) := by
  simp only [pairing,inner_sum]

@[fun_prop] lemma continuous_center {n : ℕ} (x : Site 4 n) :
    Continuous (fun p : Field n × Field (doubleIndex n)=>center x p.1 p.2) := by
  unfold center
  apply continuous_finsetSum
  intro l _
  unfold boundaryCenterRow
  split_ifs <;> fun_prop

/-- Apply an older cell gauge with inverse parameter at one current vertex. -/
def rotateOld {n : ℕ} (x : Site 4 n) (g : SU2) (X : Field (doubleIndex n)) :
    Field (doubleIndex n) :=
  gaugeAct (regionGauge (liftedRegion {x}) g⁻¹) X

@[fun_prop] lemma continuous_rotateOld {n : ℕ} (x : Site 4 n) :
    Continuous (fun p : Field (doubleIndex n)×SU2=>rotateOld x p.2 p.1) := by
  apply continuous_pi
  intro l
  let E := liftedRegion ({x} : Set (Site 4 n))
  have hg (y : Site 4 (doubleIndex n)) : Continuous
      (fun p : Field (doubleIndex n)×SU2 => regionGauge E p.2⁻¹ y) := by
    unfold regionGauge
    split_ifs
    · exact continuous_snd.inv
    · exact continuous_const
  have h := ((hg l.1).mul ((continuous_apply l).comp
    (show Continuous (fun p : Field (doubleIndex n)×SU2 => p.1) from continuous_fst))).mul
      (hg (l.1+step l.2)).inv
  exact h

private lemma kernel_rotateOld {n : ℕ} (x : Site 4 n) (s : ℝ) (V : Field n)
    (X : Field (doubleIndex n)) (g : SU2) :
    density n s (V,rotateOld x g X)=
      density n s (V,X)*Real.exp (s*(pairing g (center x V X)-pairing 1 (center x V X))) := by
  have hgauge := density_gauge n s (regionGauge (liftedRegion {x}) g⁻¹)
    X (gaugeAct (regionGauge {x} g) V)
  have hrestrict : (fun y=>regionGauge (liftedRegion {x}) g⁻¹ (doubleSite y))=
      regionGauge {x} g⁻¹ := by
    funext y
    simp only [regionGauge,liftedRegion,Set.mem_preimage,WilsonMaxwellBlock.lowerSite_doubleSite]
    by_cases h : y∈({x}:Set (Site 4 n)) <;> simp only [h,ite_true,ite_false]
  rw [hrestrict] at hgauge
  have hundo : gaugeAct (regionGauge {x} g⁻¹) (gaugeAct (regionGauge {x} g) V) = V := by
    funext l
    by_cases hl : l.1∈({x}:Set (Site 4 n)) <;>
      by_cases hr : l.1+step l.2∈({x}:Set (Site 4 n)) <;>
      simp only [gaugeAct,regionGauge,hl,hr,ite_true,ite_false,inv_one] <;> group
  rw [hundo] at hgauge
  have hl (U : Field n) :
      Real.log (density n s (U,X))=∑l : Link 4 n,
        (s*pairing (U l) (mean X l)-Real.log (Z s (mean X l))) := by
    change Real.log (∏l : Link 4 n,rho s (mean X l) (U l))=_
    rw [Real.log_prod (fun l _=>(rho_pos s (mean X l) (U l)).ne')]
    simp only [WilsonRegionalMinimum.log_rho_eq]
  have hlog : Real.log (density n s (V,rotateOld x g X)) - Real.log (density n s (V,X)) =
      s*(pairing g (center x V X)-pairing 1 (center x V X)) := by
    rw [show density n s (V,rotateOld x g X)=
      density n s (gaugeAct (regionGauge {x} g) V,X) from hgauge,hl,hl,←sum_sub_distrib]
    simp only [sub_sub_sub_cancel_right,←mul_sub,pairing_of_region,←mul_sum,
      center,pairing_sum,sum_sub_distrib]
  have he := congrArg Real.exp hlog
  rw [Real.exp_sub,Real.exp_log (density_pos _ _ _),Real.exp_log (density_pos _ _ _)] at he
  exact (div_eq_iff (density_pos _ _ _).ne').mp he |>.trans (mul_comm _ _)

/-- The factor unchanged by a variation of a link incident to the integrated
gauge vertex. It retains every original normalizer at the actual older field. -/
def exteriorWeight {n : ℕ} (x : Site 4 n) (s : ℝ) (V : Field n)
    (X : Field (doubleIndex n)) : ℝ :=
  density n s (V,X)/weight s (center x V X) 1

@[fun_prop] lemma continuous_exteriorWeight {n : ℕ} (x : Site 4 n) (s : ℝ) :
    Continuous (fun p : Field n×Field (doubleIndex n)=>exteriorWeight x s p.1 p.2) := by
  unfold exteriorWeight
  apply Continuous.div (density n s).continuous
  · simp only [weight,ContinuousMap.coe_mk]
    fun_prop
  · intro p
    exact (weight_pos _ _ _).ne'

/-- Insert a Haar integral over the older gauge at one vertex, with the
observable rotated together with the older field. -/
theorem integral_olderGauge {n : ℕ} (x : Site 4 n) (s : ℝ)
    (W : C(Field (doubleIndex n),ℝ))
    (hW : ∀ g X, W (gaugeAct g X)=W X) (V : Field n)
    (F : C(Field (doubleIndex n),ℝ)) :
    (∫X, W X*density n s (V,X)*F X) =
      ∫X, W X*exteriorWeight x s V X*
        ∫g : SU2, weight s (center x V X) g*F (rotateOld x g X) := by
  let f (X : Field (doubleIndex n)) := W X*density n s (V,X)*F X
  have hf : Continuous f := W.continuous.mul
    ((density n s).continuous.comp (continuous_const.prodMk continuous_id))
    |>.mul F.continuous
  have hi : Integrable (fun p : Field (doubleIndex n)×SU2=>f (rotateOld x p.2 p.1))
      (volume.prod volume) :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _
      (hf.comp (continuous_rotateOld x))
  have he (g : SU2) : (∫X,f (rotateOld x g X))=∫X,f X := by
    have hm := SU2WilsonAveragedGauge.measurePreserving_gaugeAct
      (regionGauge (liftedRegion {x}) g⁻¹)
    have hh := integral_map_of_stronglyMeasurable
      (μ:=(volume : Measure (Field (doubleIndex n)))) hm.measurable hf.stronglyMeasurable
    rw [hm.map_eq] at hh
    exact hh.symm
  change (∫X,f X)=_
  have hh : (∫X,∫g : SU2,f (rotateOld x g X))=∫X,f X := by
    rw [integral_integral_swap hi]
    simp_rw [he]
    simp
  rw [←hh]
  apply integral_congr_ae
  filter_upwards [] with X
  have h (g : SU2) : f (rotateOld x g X)=W X*exteriorWeight x s V X*
      (weight s (center x V X) g*F (rotateOld x g X)) := by
    simp only [f,rotateOld]
    rw [hW,show gaugeAct (regionGauge (liftedRegion {x}) g⁻¹) X=rotateOld x g X by rfl,
      kernel_rotateOld]
    unfold exteriorWeight
    simp only [weight,ContinuousMap.coe_mk,mul_sub,Real.exp_sub]
    ring
  simp_rw [h]
  exact integral_const_mul _ _

/-- Exact disintegration on the older gauge orbit, at any output field. The
remaining integration uses the actual prior and the same product Haar law. -/
theorem coarseDensity_orbit {n : ℕ} (x : Site 4 n) (s : ℝ)
    (W : C(Field (doubleIndex n),ℝ))
    (hW : ∀ g X, W (gaugeAct g X)=W X) (V : Field n) :
    coarseDensity n s W V =
      ∫X : Field (doubleIndex n), W X*exteriorWeight x s V X*Z s (center x V X) := by
  change (∫X, W X*density n s (V,X))=_
  simpa only [ContinuousMap.one_apply,mul_one,Z] using integral_olderGauge x s W hW V 1

def turn {n : ℕ} (x : Site 4 n) (μ : Fin 4) (a : Frame)
    (V : Field n) (t : ℝ) : Field n :=
  Function.update V (x,μ) (flow a t*V (x,μ))

def row {n : ℕ} (x : Site 4 n) (μ : Fin 4) (V : Field n) (X : Field (doubleIndex n)) : ℍ :=
  mean X (x,μ)*quaternion (V (x,μ))⁻¹

@[fun_prop] lemma continuous_row {n : ℕ} (x : Site 4 n) (μ : Fin 4) :
    Continuous (fun p : Field n×Field (doubleIndex n)=>row x μ p.1 p.2) := by
  unfold row
  fun_prop

def curve (Q r b : ℍ) (t : ℝ) : ℍ :=
  Q+(Real.cos t-1) • r+Real.sin t • b

private lemma turn_center {n : ℕ} (x : Site 4 n) (μ : Fin 4) (a : Frame)
    (V : Field n) (X : Field (doubleIndex n)) (t : ℝ) :
    center x (turn x μ a V t) X=
      curve (center x V X) (row x μ V X) (-(row x μ V X*generator a)) t := by
  let e : Link 4 n := (x,μ)
  have h₁ : e.1∈({x}:Set (Site 4 n)) := by simp [e]
  have h₂ := noBoth_singleton x e h₁
  have hne (l : Link 4 n) (hl : l≠e) :
      boundaryCenterRow {x} (turn x μ a V t) (mean X) l =
        boundaryCenterRow {x} V (mean X) l := by
    have he : turn x μ a V t l=V l := by
      change Function.update V e (flow a t*V e) l=_
      exact Function.update_of_ne hl _ _
    by_cases htail : l.1∈({x}:Set (Site 4 n)) <;>
      by_cases hhead : l.1+step l.2∈({x}:Set (Site 4 n)) <;>
      simp only [boundaryCenterRow,htail,hhead,ite_true,ite_false,he]
  have h := sum_eq_single (s:=(univ : Finset (Link 4 n))) e
    (f:=fun l=>boundaryCenterRow {x} (turn x μ a V t) (mean X) l-
      boundaryCenterRow {x} V (mean X) l)
    (fun l _ hl=>by rw [hne l hl,sub_self]) (by simp)
  rw [sum_sub_distrib] at h
  change center x (turn x μ a V t) X - center x V X = _ at h
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  have hh : quaternion (flow a t)⁻¹=Real.cos t • (1:ℍ)-Real.sin t • generator a := by
    rw [quaternion_inv_star,quaternion_flow]
    have ha : star (generator a)= -generator a := by
      apply Quaternion.ext <;> simp [Quaternion.re_star,Quaternion.imI_star,
        Quaternion.imJ_star,Quaternion.imK_star,WilsonKernelOutputResponse.generator_re]
    simp only [star_add,Quaternion.star_smul,star_one,ha,smul_neg,sub_eq_add_neg]
  simp only [boundaryCenterRow,h₁,h₂,ite_true,ite_false,turn,e,Function.update_self,
    mul_inv_rev,quaternion_mul,hh,mul_assoc,mul_sub,mul_smul_comm,mul_one,curve,
    sub_smul,one_smul,smul_neg,row]
  abel

private lemma turn_exteriorWeight {n : ℕ} (x : Site 4 n) (μ : Fin 4) (a : Frame)
    (s : ℝ) (V : Field n) (X : Field (doubleIndex n)) (t : ℝ) :
    exteriorWeight x s (turn x μ a V t) X=exteriorWeight x s V X := by
  let e : Link 4 n := (x,μ)
  have h₁ : e.1∈({x}:Set (Site 4 n)) := by simp [e]
  have h₂ := noBoth_singleton x e h₁
  let u := turn x μ a V t
  have hel (l : Link 4 n) :
      pairing 1 (boundaryCenterRow {x} u (mean X) l) -
        pairing 1 (boundaryCenterRow {x} V (mean X) l)=
      pairing (u l) (mean X l)-pairing (V l) (mean X l) := by
    by_cases h : l=e
    · subst l
      have hh (v : SU2) (m : ℍ) : pairing 1 (m*quaternion v⁻¹)=pairing v m := by
        have h := pairing_frame (1:SU2) v⁻¹ 1 (m*quaternion v⁻¹)
        simpa only [one_mul,inv_inv,frame_apply,quaternion_one,←quaternion_mul,mul_assoc,
          inv_mul_cancel,mul_one] using h.symm
      simp only [boundaryCenterRow,h₁,h₂,ite_true,ite_false,hh]
    · have he : u l=V l := by
        change Function.update V e (flow a t*V e) l=_
        exact Function.update_of_ne h _ _
      by_cases htail : l.1∈({x}:Set (Site 4 n)) <;>
        by_cases hhead : l.1+step l.2∈({x}:Set (Site 4 n)) <;>
        simp only [boundaryCenterRow,htail,hhead,ite_true,ite_false,he,sub_self]
  have he : pairing 1 (center x u X)-pairing 1 (center x V X) =
      ∑l, (pairing (u l) (mean X l)-pairing (V l) (mean X l)) := by
    simp only [center,pairing_sum,←sum_sub_distrib,hel]
  have hw (v : Field n) : 0<exteriorWeight x s v X :=
    div_pos (density_pos n s _) (weight_pos _ _ _)
  apply Real.strictMonoOn_log.injOn (Set.mem_Ioi.mpr (hw u)) (Set.mem_Ioi.mpr (hw V))
  have hl (v : Field n) :
      Real.log (exteriorWeight x s v X) =
      ∑l : Link 4 n, (s*pairing (v l) (mean X l)-Real.log (Z s (mean X l))) -
        s*pairing 1 (center x v X) := by
    unfold exteriorWeight
    rw [Real.log_div (density_pos _ _ _).ne' (weight_pos _ _ _).ne']
    change Real.log (∏l : Link 4 n,rho s (mean X l) (v l)) - _=_
    rw [Real.log_prod (fun l _ => (rho_pos _ _ _).ne')]
    simp only [WilsonRegionalMinimum.log_rho_eq,weight,ContinuousMap.coe_mk,Real.log_exp]
  rw [hl,hl]
  simp only [sum_sub_distrib,←mul_sum] at he ⊢
  linarith only [congrArg (fun f : ℝ=>s*f) he]

/-- Exact current-link marginal as an older-field mixture of radial Haar
integrals. The factor outside each radial integral is independent of the turn. -/
theorem coarseDensity_turn {n : ℕ} (x : Site 4 n) (μ : Fin 4) (a : Frame) (s : ℝ)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀ g X, W (gaugeAct g X)=W X)
    (V : Field n) (t : ℝ) :
    coarseDensity n s W (turn x μ a V t)=∫X : Field (doubleIndex n),
      W X*exteriorWeight x s V X*
        Z s (curve (center x V X) (row x μ V X) (-(row x μ V X*generator a)) t) := by
  rw [coarseDensity_orbit x s W hW]
  simp only [turn_exteriorWeight,turn_center]

private def curveVelocity (r b : ℍ) (t : ℝ) : ℍ :=
  (-Real.sin t) • r+Real.cos t • b

private def curveAcceleration (r b : ℍ) (t : ℝ) : ℍ :=
  (-Real.cos t) • r+(-Real.sin t) • b

@[simp] private lemma curve_zero (Q r b : ℍ) : curve Q r b 0=Q := by
  simp [curve]

@[simp] private lemma curveVelocity_zero (r b : ℍ) : curveVelocity r b 0=b := by
  simp [curveVelocity]

@[simp] private lemma curveAcceleration_zero (r b : ℍ) : curveAcceleration r b 0= -r := by
  simp [curveAcceleration]

private lemma hasDerivAt_curve (Q r b : ℍ) (t : ℝ) :
    HasDerivAt (curve Q r b) (curveVelocity r b t) t := by
  exact (((Real.hasDerivAt_cos t).sub_const 1).smul_const r).const_add Q |>.add
    ((Real.hasDerivAt_sin t).smul_const b)

private lemma hasDerivAt_curveVelocity (r b : ℍ) (t : ℝ) :
    HasDerivAt (curveVelocity r b) (curveAcceleration r b t) t :=
  ((Real.hasDerivAt_sin t).neg.smul_const r).add ((Real.hasDerivAt_cos t).smul_const b)

/-- The first derivative of the angular log integral in a tangent direction. -/
def orbitScore (s : ℝ) (Q b : ℍ) : ℝ :=
  (∫g : SU2, weight s Q g*(s*pairing g b))/Z s Q

private def orbitScoreSquare (s : ℝ) (Q b : ℍ) : ℝ :=
  (∫g : SU2, weight s Q g*(s*pairing g b)^2)/Z s Q

/-- Negative-log curvature after the one-site gauge integration. It keeps
the covariance inside this orbit, including at a zero combined center. -/
def orbitContact (s : ℝ) (Q r b : ℍ) : ℝ :=
  orbitScore s Q r - (orbitScoreSquare s Q b-(orbitScore s Q b)^2)

@[fun_prop] lemma continuous_orbitScore (s : ℝ) :
    Continuous (fun p : ℍ×ℍ=>orbitScore s p.1 p.2) := by
  unfold orbitScore
  apply Continuous.div ?_ (continuous_Z.comp (continuous_const.prodMk continuous_fst))
    (fun p=> (Z_pos s p.1).ne')
  have h : Continuous (fun p : (ℍ×ℍ)×SU2 =>
      weight s p.1.1 p.2*(s*pairing p.2 p.1.2)) := by
    simp only [weight,ContinuousMap.coe_mk]
    fun_prop
  have hc := continuous_parametric_integral_of_continuous (μ:=(volume : Measure SU2))
    (f:=fun (q : ℍ×ℍ) (g : SU2)=>weight s q.1 g*(s*pairing g q.2))
    h (s:=Set.univ) isCompact_univ
  simpa only [Measure.restrict_univ] using hc

@[fun_prop] private lemma continuous_orbitScoreSquare (s : ℝ) :
    Continuous (fun p : ℍ×ℍ=>orbitScoreSquare s p.1 p.2) := by
  unfold orbitScoreSquare
  apply Continuous.div ?_ (continuous_Z.comp (continuous_const.prodMk continuous_fst))
    (fun p=> (Z_pos s p.1).ne')
  have h : Continuous (fun p : (ℍ×ℍ)×SU2 =>
      weight s p.1.1 p.2*(s*pairing p.2 p.1.2)^2) := by
    simp only [weight,ContinuousMap.coe_mk]
    fun_prop
  have hc := continuous_parametric_integral_of_continuous (μ:=(volume : Measure SU2))
    (f:=fun (q : ℍ×ℍ) (g : SU2)=>weight s q.1 g*(s*pairing g q.2)^2)
    h (s:=Set.univ) isCompact_univ
  simpa only [Measure.restrict_univ] using hc

@[fun_prop] lemma continuous_orbitContact (s : ℝ) :
    Continuous (fun p : ℍ×ℍ×ℍ=>orbitContact s p.1 p.2.1 p.2.2) := by
  unfold orbitContact
  fun_prop

private lemma pairing_deriv {f : ℝ→ℍ} {b : ℍ} {t : ℝ}
    (g : SU2) (hf : HasDerivAt f b t) :
    HasDerivAt (fun u=>pairing g (f u)) (pairing g b) t := by
  exact (hasDerivAt_const t (quaternion g)).inner ℝ hf |>.congr_deriv (by
    simp [pairing])

section Mixture
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [IsProbabilityMeasure μ]

open WilsonBlockElimination CompactTransferGap.IntegralKernel

private lemma ci {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    {f : Y→ℝ} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Density on the remaining older variables after the angular integral.
The input factor A keeps all normalizers of the original incoming kernel. -/
def orbitWeight (s : ℝ) (A : C(X,ℝ)) (Q : C(X,ℍ)) : C(X,ℝ) :=
  ⟨fun x=>A x*Z s (Q x), by
    have hp : Continuous (fun x : X => (s,Q x)) := continuous_const.prodMk Q.continuous
    have h := A.continuous.mul (continuous_Z.comp hp)
    exact h⟩

omit [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private lemma orbitWeight_pos (s : ℝ) (A : C(X,ℝ)) (Q : C(X,ℍ)) (hA : ∀x,0<A x) :
    ∀ x,0<orbitWeight s A Q x := fun x=>mul_pos (hA x) (Z_pos s (Q x))

def scoreMap (s : ℝ) (Q b : C(X,ℍ)) : C(X,ℝ) :=
  ⟨fun x=>orbitScore s (Q x) (b x), by fun_prop⟩

def contactMap (s : ℝ) (Q r b : C(X,ℍ)) : C(X,ℝ) :=
  ⟨fun x=>orbitContact s (Q x) (r x) (b x), by fun_prop⟩

private def squareMap (s : ℝ) (Q b : C(X,ℍ)) : C(X,ℝ) :=
  ⟨fun x=>orbitScoreSquare s (Q x) (b x), by fun_prop⟩

omit [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private lemma contactMap_eq (s : ℝ) (Q r b : C(X,ℍ)) :
    contactMap s Q r b=scoreMap s Q r-(squareMap s Q b-(scoreMap s Q b)^2) := by
  ext x
  rfl

/-- Differentiate the actual two-stage integral. The first contact already
includes the angular variance. The second covariance is on the integrated
orbit law on the older fields, with the identical normalization. -/
theorem orbit_mixture_second (s : ℝ) (A : C(X,ℝ)) (hA : ∀x,0<A x)
    (Q r b : C(X,ℍ)) :
    deriv (deriv (fun t=>-Real.log (∫x, A x*Z s (curve (Q x) (r x) (b x) t) ∂μ))) 0=
      expectation μ (orbitWeight s A Q) (contactMap s Q r b)-
        covariance μ (orbitWeight s A Q) (scoreMap s Q b) (scoreMap s Q b) := by
  let ν := μ.prod (volume : Measure SU2)
  let v (t : ℝ) (p : X×SU2) := s*pairing p.2 (curveVelocity (r p.1) (b p.1) t)
  let c (t : ℝ) (p : X×SU2) := s*pairing p.2 (curveAcceleration (r p.1) (b p.1) t)
  let f (t : ℝ) (p : X×SU2) := A p.1*weight s (curve (Q p.1) (r p.1) (b p.1) t) p.2
  let f₁ (t : ℝ) (p : X×SU2) := f t p * v t p
  let f₂ (t : ℝ) (p : X×SU2) := f t p*((v t p)^2+c t p)
  have hf : Continuous f.uncurry := by dsimp [f,curve,weight,Function.uncurry]; fun_prop
  have hv : Continuous v.uncurry := by dsimp [v,curveVelocity,Function.uncurry]; fun_prop
  have hc : Continuous c.uncurry := by dsimp [c,curveAcceleration,Function.uncurry]; fun_prop
  have hf₁ : Continuous f₁.uncurry := hf.mul hv
  have hf₂ : Continuous f₂.uncurry := hf.mul ((hv.pow 2).add hc)
  have hfd (t : ℝ) (p : X×SU2) : HasDerivAt (fun u=>f u p) (f₁ t p) t := by
    have h := ((pairing_deriv p.2 (hasDerivAt_curve (Q p.1) (r p.1) (b p.1) t)).const_mul s).exp
    convert h.const_mul (A p.1) using 1 <;> try rfl
    all_goals
      dsimp only [f₁,f,v,weight,ContinuousMap.coe_mk]
      ring
  have hf₁d (t : ℝ) (p : X×SU2) : HasDerivAt (fun u=>f₁ u p) (f₂ t p) t := by
    have h := (hfd t p).mul
      ((pairing_deriv p.2 (hasDerivAt_curveVelocity (r p.1) (b p.1) t)).const_mul s)
    convert h using 1 <;> first | rfl | ring
  let I (t : ℝ) := ∫p,f t p ∂ν
  let I₁ (t : ℝ) := ∫p,f₁ t p ∂ν
  let I₂ (t : ℝ) := ∫p,f₂ t p ∂ν
  have hd (t : ℝ) : HasDerivAt I (I₁ t) t :=
    Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous ν f f₁ hf hf₁ hfd t
  have hdd (t : ℝ) : HasDerivAt I₁ (I₂ t) t :=
    Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous ν f₁ f₂ hf₁ hf₂ hf₁d t
  have hconst : ∀t : ℝ, Continuous (fun p : X×SU2 => (t,p)) := fun _=>continuous_const.prodMk continuous_id
  have hIF (t : ℝ) : I t=∫x,A x*Z s (curve (Q x) (r x) (b x) t) ∂μ := by
    have h := ci ν (hf.comp (hconst t))
    have hfT : Integrable (f t) ν := h
    unfold I
    rw [integral_prod _ hfT]
    simp only [f,integral_const_mul,Z]
  have hp (t : ℝ) : 0<I t := by
    rw [hIF]
    exact partition_pos μ
      (orbitWeight s A ⟨fun x=>curve (Q x) (r x) (b x) t,by unfold curve;fun_prop⟩)
      (orbitWeight_pos s A _ hA)
  have h₁ : deriv (fun t=>-Real.log (I t))=fun t=>-I₁ t/I t := by
    funext t
    change deriv (-(fun u=>Real.log (I u))) t=_
    simpa only [neg_div] using ((hd t).log (hp t).ne').neg.deriv
  have h₂ : deriv (deriv (fun t=>-Real.log (I t))) 0=
      -(I₂ 0/I 0)+(I₁ 0/I 0)^2 := by
    rw [h₁]
    change deriv (-I₁/I) 0=_
    rw [((hdd 0).neg.div (hd 0) (hp 0).ne').deriv]
    field_simp [(hp 0).ne']
    simp only [Pi.neg_apply]
    ring
  let D := orbitWeight s A Q
  have hI : I 0=(∫x,D x ∂μ) := by
    simpa only [curve_zero,D,orbitWeight,ContinuousMap.coe_mk] using hIF 0
  have hb (d : C(X,ℍ)) (x : X) :
      (∫g : SU2,weight s (Q x) g*(s*pairing g (d x)))=
        Z s (Q x)*orbitScore s (Q x) (d x) := by
    unfold orbitScore
    rw [mul_comm (Z s (Q x)),div_mul_cancel₀ _ (Z_pos s (Q x)).ne']
  have hb₂ (x : X) :
      (∫g : SU2,weight s (Q x) g*(s*pairing g (b x))^2)=
        Z s (Q x)*orbitScoreSquare s (Q x) (b x) := by
    unfold orbitScoreSquare
    rw [mul_comm (Z s (Q x)),div_mul_cancel₀ _ (Z_pos s (Q x)).ne']
  have hI₁ : I₁ 0/I 0=expectation μ D (scoreMap s Q b) := by
    rw [hI]
    change (∫p,f₁ 0 p ∂ν)/(∫x,D x ∂μ)=_
    have h := ci ν (hf₁.comp (hconst 0))
    have hi : Integrable (f₁ 0) ν := h
    rw [integral_prod _ hi]
    have h (x : X) : (∫g : SU2,f₁ 0 (x,g))=D x*scoreMap s Q b x := by
      simp only [f₁,v,f,curve_zero,curveVelocity_zero,mul_assoc,integral_const_mul,hb,D,
        orbitWeight,scoreMap,ContinuousMap.coe_mk]
    simp only [h,expectation]
  have hI₂ : I₂ 0/I 0=
      expectation μ D (squareMap s Q b-scoreMap s Q r) := by
    rw [hI]
    change (∫p,f₂ 0 p ∂ν)/(∫x,D x ∂μ)=_
    have h := ci ν (hf₂.comp (hconst 0))
    have hi : Integrable (f₂ 0) ν := h
    rw [integral_prod _ hi]
    have h (x : X) : (∫g : SU2,f₂ 0 (x,g))=
        D x*(squareMap s Q b-scoreMap s Q r) x := by
      simp only [f₂,v,c,f,curve_zero,curveVelocity_zero,curveAcceleration_zero,
        pairing,inner_neg_right,mul_neg,←sub_eq_add_neg,mul_assoc,integral_const_mul]
      have he (d : C(X,ℍ)) (g : SU2) : ⟪quaternion g,d x⟫_ℝ=pairing g (d x) := rfl
      simp only [he,mul_sub,
        integral_sub (ci volume (by dsimp [weight]; fun_prop : Continuous
          (fun g : SU2 => weight s (Q x) g*(s*pairing g (b x))^2)))
          (ci volume (by dsimp [weight]; fun_prop : Continuous
          (fun g : SU2 => weight s (Q x) g*(s*pairing g (r x))))),
        hb,hb₂,D,orbitWeight,scoreMap,squareMap,ContinuousMap.coe_mk,
        ContinuousMap.sub_apply]
      ring
    simp only [h,expectation]
  simp_rw [←hIF]
  rw [h₂,hI₁,hI₂,contactMap_eq]
  simp only [expectation_sub,covariance,pow_two]
  ring

end Mixture

private lemma orbitContact_eq_second (s : ℝ) (Q r b : ℍ) :
    orbitContact s Q r b=deriv (deriv (fun t=>-Real.log (Z s (curve Q r b t)))) 0 := by
  have h := orbit_mixture_second (volume : Measure SU2) s (ContinuousMap.const SU2 1)
    (fun _ => zero_lt_one) (ContinuousMap.const SU2 Q) (ContinuousMap.const SU2 r)
    (ContinuousMap.const SU2 b)
  have h₁ (c : ℝ) : expectation (volume : Measure SU2)
        (orbitWeight s (ContinuousMap.const SU2 1) (ContinuousMap.const SU2 Q))
        (ContinuousMap.const SU2 c)=c := by
    let D := orbitWeight s (ContinuousMap.const SU2 1) (ContinuousMap.const SU2 Q)
    have hD : ∀g,0<D g := orbitWeight_pos _ _ _ (fun _=>zero_lt_one)
    change expectation volume D (ContinuousMap.const SU2 c)=c
    rw [←mul_one (ContinuousMap.const SU2 c),expectation_const_mul,expectation_one volume D hD,mul_one]
  unfold covariance at h
  change deriv (deriv (fun t=>-Real.log
      (∫_g : SU2, (1:ℝ)*Z s (curve Q r b t)))) 0 = _ at h
  simp only [one_mul,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at h
  have he : (scoreMap s (ContinuousMap.const SU2 Q) (ContinuousMap.const SU2 b))*
      (scoreMap s (ContinuousMap.const SU2 Q) (ContinuousMap.const SU2 b))=
        ContinuousMap.const SU2 ((orbitScore s Q b)^2) := by ext; simp [scoreMap,pow_two]
  rw [he,h₁] at h
  change deriv (deriv (fun t=>-Real.log (Z s (curve Q r b t)))) 0 =
    expectation _ _ (ContinuousMap.const SU2 (orbitContact s Q r b)) -
      ((orbitScore s Q b)^2 -
        expectation _ _ (ContinuousMap.const SU2 (orbitScore s Q b)) *
          expectation _ _ (ContinuousMap.const SU2 (orbitScore s Q b))) at h
  simp only [h₁,pow_two,sub_self,sub_zero] at h
  exact h.symm

/-- Exact conditional curvature of a nonzero orbit center. The first term
keeps the transverse gauge response. The last term is its radial variance. -/
theorem orbitContact_radial (s : ℝ) (Q r b : ℍ) (hQ : Q≠0) :
    let m := ‖Q‖
    let d := ⟪Q,b⟫_ℝ/m
    orbitContact s Q r b =
      s*radialMean s m*(⟪Q,r⟫_ℝ/m-(‖b‖^2-d^2)/m)-s^2*radialVariance (s*m)*d^2 := by
  let f := curve Q r b
  let m := ‖Q‖
  let d := ⟪Q,b⟫_ℝ/m
  have hf : ContDiff ℝ 2 f := by unfold f curve; fun_prop
  have hf0 : f 0=Q:=curve_zero Q r b
  have hd (t : ℝ) : HasDerivAt f (curveVelocity r b t) t := hasDerivAt_curve Q r b t
  have hdf : deriv f=curveVelocity r b:=funext (fun t=>(hd t).deriv)
  have hdf0 : deriv f 0=b:=hdf ▸ curveVelocity_zero r b
  have hddf0 : deriv (deriv f) 0= -r := by
    rw [hdf,(hasDerivAt_curveVelocity r b 0).deriv,curveAcceleration_zero]
  have hzero : f 0≠0 := by rwa [hf0]
  have hn : HasDerivAt (fun t=>‖f t‖) d 0 := by
    simpa only [hf0,curveVelocity_zero] using hasDerivAt_norm (hd 0) hzero
  have hn₂ := hasDerivAt_deriv_norm_general hf hzero
  rw [hdf0,hddf0,hf0,hn.deriv,inner_neg_right] at hn₂
  have hr := ((hasDerivAt_radialMean_variance s ‖f 0‖).comp (h := fun t => ‖f t‖) 0 hn).const_mul s
  have hhr := (hr.mul hn₂).neg
  have hform : (-((fun y=>s*(radialMean s ∘ fun t=>‖f t‖) y)*
      deriv (fun t=>‖f t‖))) =
      (fun t : ℝ=>-(s*radialMean s ‖f t‖*deriv (fun u=>‖f u‖) t)) := by
    funext t
    rfl
  rw [hform] at hhr
  have he : deriv (fun t=>-Real.log (Z s (f t)))=ᶠ[𝓝 (0:ℝ)]
      (fun t=>- (s*radialMean s ‖f t‖*deriv (fun u=>‖f u‖) t)) := by
    filter_upwards [hf.continuous.continuousAt.eventually_ne hzero] with t ht
    have hnT := hasDerivAt_norm (hd t) ht
    have hlog := ((hasDerivAt_log_radialZ s ‖f t‖).comp (h := fun t => ‖f t‖) t hnT).neg
    have hZ : (fun u=>-Real.log (Z s (f u)))=fun u=>-Real.log (radialZ s ‖f u‖) := by
      funext u; rw [Z_eq_radial]; rfl
    rw [hZ,hnT.deriv]
    change deriv (-(fun u=>Real.log (radialZ s ‖f u‖))) t=_
    exact hlog.deriv
  change orbitContact s Q r b=_
  rw [orbitContact_eq_second]
  have hh := (hhr.congr_of_eventuallyEq he).deriv
  change deriv (deriv (fun t=>-Real.log (Z s (f t)))) 0=_ at hh
  rw [hh]
  simp only [hf0,hn.deriv,Function.comp_apply,pow_two]
  change _ = s*radialMean s m*(⟪Q,r⟫_ℝ/m-(‖b‖*‖b‖-d*d)/m)-
    s*s*radialVariance (s*m)*(d*d)
  rw [sub_div]
  ring

/-- A uniform positive contact after the exact angular integration. The
center-length and directional alignment are local, on a single star. -/
theorem orbitContact_near_aligned {s ε : ℝ} (hs : 0≤s) (hε : 0≤ε) (hε₁ : ε≤1)
    (Q r b : ℍ) (hm : 8-ε≤‖Q‖) (hb : ‖b‖≤1) (ha : 1-ε≤⟪Q,r⟫_ℝ/‖Q‖) :
    s*(7/8-2*ε)-4≤orbitContact s Q r b := by
  let m:=‖Q‖
  let d:=⟪Q,b⟫_ℝ/m
  have hm₇ : 7≤m := by linarith only [hm,hε₁]
  have hm' : 0<m := by linarith only [hm₇]
  have hQ : Q≠0:=norm_ne_zero_iff.mp hm'.ne'
  have hmean : 0≤radialMean s m := radialMean_nonneg hs hm'.le
  have hdef : s*(1-radialMean s m)≤8/7 := by
    have h := normalizer_coefficient_le (mul_nonneg hs hm'.le)
    rw [←radialMean_scale s m] at h
    have hp := mul_le_mul_of_nonneg_right hm₇ (mul_nonneg hs (sub_nonneg.mpr (radialMean_le_one s m)))
    nlinarith only [h,hp]
  have hd : |d|≤1 := by
    rw [show d=⟪Q,b⟫_ℝ/m by rfl,abs_div,abs_of_pos hm']
    apply (div_le_iff₀ hm').mpr
    rw [one_mul]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg Q) hb)
  have hd₂ : d^2≤1 := by
    have h := abs_le.mp hd
    nlinarith only [mul_nonneg (by linarith [h.1] : 0≤1+d) (by linarith [h.2] : 0≤1-d)]
  have hb₂ : ‖b‖^2≤1 := by nlinarith [mul_nonneg (norm_nonneg b) (by linarith : 0≤1-‖b‖)]
  have hdir : (7/8:ℝ)-2*ε≤⟪Q,r⟫_ℝ/m-(‖b‖^2-d^2)/m := by
    have h : (‖b‖^2-d^2)/m≤(1/8:ℝ)+ε := (div_le_iff₀ hm').mpr
      (by nlinarith only [hb₂,sq_nonneg d,hm,mul_le_mul_of_nonneg_left hm₇ hε])
    linarith only [ha,h]
  have hvar : s^2*radialVariance (s*m)≤(104/49:ℝ) := by
    have h := scaled_radialVariance_le (show 0≤s*m by positivity)
    have hm₂ : (49:ℝ)≤m^2 := by nlinarith only [hm₇,sq_nonneg (m-7)]
    have hh := mul_le_mul_of_nonneg_right hm₂ (mul_nonneg (sq_nonneg s) (radialVariance_nonneg (s*m)))
    nlinarith only [h,hh]
  have hfirst : s*(7/8-2*ε)-8/7≤
      s*radialMean s m*(⟪Q,r⟫_ℝ/m-(‖b‖^2-d^2)/m) := by
    have h := mul_le_mul_of_nonneg_left hdir (mul_nonneg hs hmean)
    have h' := mul_le_of_le_one_right (mul_nonneg hs (sub_nonneg.mpr (radialMean_le_one s m)))
      (show (7/8:ℝ)-2*ε≤1 by linarith only [hε])
    nlinarith only [h,h',hdef]
  have hlast : s^2*radialVariance (s*m)*d^2≤(104/49:ℝ) :=
    (mul_le_of_le_one_right (mul_nonneg (sq_nonneg s) (radialVariance_nonneg _)) hd₂).trans hvar
  rw [orbitContact_radial s Q r b hQ]
  change s*(7/8-2*ε)-4≤s*radialMean s m*(⟪Q,r⟫_ℝ/m-(‖b‖^2-d^2)/m)-s^2*radialVariance (s*m)*d^2
  linarith only [hfirst,hlast]

private def pairingScore (s : ℝ) (q : ℍ) : C(SU2,ℝ) :=
  ⟨fun g=>s*pairing g q, by fun_prop⟩

/-- The remaining score sees only the projection of the one rotated row
onto the aggregate direction of its star. -/
theorem orbitScore_radial (s : ℝ) (Q b : ℍ) (hQ : Q≠0) :
    orbitScore s Q b=s*radialMean s ‖Q‖*(⟪Q,b⟫_ℝ/‖Q‖) := by
  let f (t : ℝ) := Q+t • b
  have hf : HasDerivAt f b 0 := by
    simpa only [f,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const b).const_add Q
  have hf0 : f 0=Q := by simp [f]
  have hs := ((SU2WilsonAveragedStein.contDiff_Z s).log (fun q=>(Z_pos s q).ne')).differentiable
    (by simp)
  have hlog := (hs (f 0)).hasFDerivAt.comp_hasDerivAt (f := f) 0 hf
  rw [hf0,WilsonKernelGlobalJets.logZ_fderiv] at hlog
  have hnorm := hasDerivAt_norm hf (by rwa [hf0])
  rw [hf0] at hnorm
  have hn := (hasDerivAt_log_radialZ s ‖f 0‖).comp (h := fun t => ‖f t‖) 0 hnorm
  have he : (fun t=>Real.log (Z s (f t)))=fun t=>Real.log (radialZ s ‖f t‖) := by
    funext t
    rw [Z_eq_radial]
    rfl
  have hh := hlog.deriv
  change deriv (fun t=>Real.log (Z s (f t))) 0=_ at hh
  have hn' := hn.deriv
  change deriv (fun t=>Real.log (radialZ s ‖f t‖)) 0=_ at hn'
  rw [he,hn',hf0] at hh
  have hmark : pairingScore s b = ContinuousMap.const SU2 s * WilsonKernelGlobalJets.pairingMark b := by
    ext g; simp [pairingScore,WilsonKernelGlobalJets.pairingMark]
  change expectation volume (weight s Q) (pairingScore s b)=_
  rw [hmark,expectation_const_mul]
  exact hh.symm

/-- All-field bounds on the exact orbit score and contact, including
vanishing combined means. The independence of the direction and
volume makes these bounds available on the exceptional sector. -/
theorem orbit_bounds {s : ℝ} (hs : 0≤s) (Q r b : ℍ)
    (hr : ‖r‖≤1) (hb : ‖b‖≤1) :
    |orbitScore s Q b|≤s ∧ -(s+s^2)≤orbitContact s Q r b := by
  let D := weight s Q
  have hD : ∀g,0<D g := weight_pos s Q
  have hconst (c : ℝ) : expectation volume D (ContinuousMap.const SU2 c)=c := by
    rw [←mul_one (ContinuousMap.const SU2 c),expectation_const_mul,expectation_one volume D hD,mul_one]
  have hpair (q : ℍ) (hq : ‖q‖≤1) (g : SU2) : |pairingScore s q g|≤s := by
    change |s*pairing g q|≤s
    rw [abs_mul,abs_of_nonneg hs]
    exact mul_le_of_le_one_right hs ((abs_pairing_le _ _).trans hq)
  have hlow (q : ℍ) (hq : ‖q‖≤1) : -s≤orbitScore s Q q := by
    have h := expectation_mono volume D (ContinuousMap.const SU2 (-s)) (pairingScore s q)
      hD (fun g=>(abs_le.mp (hpair q hq g)).1)
    rwa [hconst] at h
  have hhigh : orbitScore s Q b≤s := by
    have h := expectation_mono volume D (pairingScore s b) (ContinuousMap.const SU2 s)
      hD (fun g=>(abs_le.mp (hpair b hb g)).2)
    rwa [hconst] at h
  have hsq : orbitScoreSquare s Q b≤s^2 := by
    have h := expectation_mono volume D ((pairingScore s b)^2) (ContinuousMap.const SU2 (s^2))
      hD (fun g=>by
        change (pairingScore s b g)^2≤s^2
        exact sq_le_sq.mpr (by simpa only [abs_of_nonneg hs] using hpair b hb g))
    rwa [hconst] at h
  refine ⟨abs_le.mpr ⟨hlow b hb,hhigh⟩,?_⟩
  unfold orbitContact
  linarith only [hlow r hr,hsq,sq_nonneg (orbitScore s Q b)]

variable {n : ℕ}

def centerMap (x : Site 4 n) (V : Field n) : C(Field (doubleIndex n),ℍ) :=
  (⟨fun p=>center (n:=n) x p.1 p.2, continuous_center (n:=n) x⟩ :
    C(Field n × Field (doubleIndex n),ℍ)).curry V

def rowMap (x : Site 4 n) (μ : Fin 4) (V : Field n) : C(Field (doubleIndex n),ℍ) :=
  (⟨fun p=>row (n:=n) x μ p.1 p.2, continuous_row (n:=n) x μ⟩ :
    C(Field n × Field (doubleIndex n),ℍ)).curry V

def turnVelocity (x : Site 4 n) (μ : Fin 4) (a : Frame) (V : Field n) :
    C(Field (doubleIndex n),ℍ) :=
  ⟨fun X=>-(rowMap (n:=n) x μ V X*generator a),
    ((rowMap (n:=n) x μ V).continuous.mul continuous_const).neg⟩

private def turnInputWeight (x : Site 4 n) (s : ℝ)
    (W : C(Field (doubleIndex n),ℝ)) (V : Field n) : C(Field (doubleIndex n),ℝ) :=
  W*(⟨fun p=>exteriorWeight (n:=n) x s p.1 p.2, continuous_exteriorWeight (n:=n) x s⟩ :
    C(Field n × Field (doubleIndex n),ℝ)).curry V

def turnWeight (x : Site 4 n) (s : ℝ) (W : C(Field (doubleIndex n),ℝ)) (V : Field n) :
    C(Field (doubleIndex n),ℝ) :=
  orbitWeight s (turnInputWeight (n:=n) x s W V) (centerMap (n:=n) x V)

private lemma turnWeight_pos (x : Site 4 n) (s : ℝ) (W : C(Field (doubleIndex n),ℝ))
    (hW : ∀X,0<W X) (V : Field n) (X : Field (doubleIndex n)) :
    0<turnWeight (n:=n) x s W V X :=
  mul_pos (mul_pos (hW X) (div_pos (density_pos n s _) (weight_pos _ _ _))) (Z_pos _ _)

/-- Signed curvature of the actual current marginal along one physical
link rotation. Every older field remains in the normalized integral. -/
theorem coarseDensity_turn_second (x : Site 4 n) (μ : Fin 4) (a : Frame) (s : ℝ)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀X,0<W X)
    (hgauge : ∀ g X, W (gaugeAct g X)=W X) (V : Field n) :
    let Q := centerMap (n:=n) x V
    let R := rowMap (n:=n) x μ V
    let B := turnVelocity (n:=n) x μ a V
    let D := turnWeight (n:=n) x s W V
    deriv (deriv (fun t=>-Real.log (coarseDensity n s W (turn x μ a V t)))) 0 =
      expectation volume D (contactMap s Q R B)-
        covariance volume D (scoreMap s Q B) (scoreMap s Q B) := by
  dsimp only
  let A := turnInputWeight x s W V
  have hA (X : Field (doubleIndex n)) : 0<A X :=
    mul_pos (hW X) (div_pos (density_pos n s _) (weight_pos _ _ _))
  simp_rw [coarseDensity_turn (n:=n) x μ a s W hgauge V]
  exact orbit_mixture_second volume s A hA (centerMap (n:=n) x V) (rowMap (n:=n) x μ V) (turnVelocity (n:=n) x μ a V)

/-- Exact debit below the uniform good-star contact. This continuous mark
includes the complement of the good region in the same posterior. -/
def contactDebit (x : Site 4 n) (μ : Fin 4) (a : Frame) (s : ℝ) (V : Field n) :
    C(Field (doubleIndex n),ℝ) :=
  ⟨fun X=>max (7*s/8-4-contactMap s (centerMap (n:=n) x V) (rowMap (n:=n) x μ V) (turnVelocity (n:=n) x μ a V) X) 0,
    (continuous_const.sub (contactMap s (centerMap (n:=n) x V) (rowMap (n:=n) x μ V)
      (turnVelocity (n:=n) x μ a V)).continuous).max continuous_const⟩

private lemma norm_row_le (x : Site 4 n) (μ : Fin 4) (V : Field n) (X : Field (doubleIndex n)) :
    ‖row x μ V X‖≤1 := by
  unfold row
  rw [norm_mul,norm_quaternion,mul_one]
  exact norm_mean_le X _

private lemma norm_turnVelocity_le (x : Site 4 n) (μ : Fin 4) (a : Frame)
    (V : Field n) (X : Field (doubleIndex n)) : ‖turnVelocity (n:=n) x μ a V X‖≤1 := by
  change ‖-(row x μ V X*generator a)‖≤1
  rw [norm_neg,norm_mul,show ‖generator a‖=1 from norm_quaternion a.1,mul_one]
  exact norm_row_le x μ V X

theorem contactDebit_le (x : Site 4 n) (μ : Fin 4) (a : Frame) {s : ℝ} (hs : 0≤s)
    (V : Field n) (X : Field (doubleIndex n)) : contactDebit (n:=n) x μ a s V X≤2*s+s^2 := by
  have h := (orbit_bounds hs (center x V X) (row x μ V X) (turnVelocity (n:=n) x μ a V X)
    (norm_row_le x μ V X) (norm_turnVelocity_le x μ a V X)).2
  apply max_le _ (by positivity)
  change 7*s/8-4-orbitContact s (center x V X) (row x μ V X) (turnVelocity (n:=n) x μ a V X)≤_
  linarith only [h,hs]

theorem contactDebit_le_of_near_aligned (x : Site 4 n) (μ : Fin 4) (a : Frame)
    {s ε : ℝ} (hs : 0≤s) (hε : 0≤ε) (hε₁ : ε≤1)
    (V : Field n) (X : Field (doubleIndex n)) (hm : 8-ε≤‖center x V X‖)
    (ha : 1-ε≤⟪center x V X,row x μ V X⟫_ℝ/‖center x V X‖) :
    contactDebit (n:=n) x μ a s V X≤2*s*ε := by
  have h := orbitContact_near_aligned hs hε hε₁ (center x V X) (row x μ V X)
    (turnVelocity (n:=n) x μ a V X) hm (norm_turnVelocity_le x μ a V X) ha
  apply max_le _ (by positivity)
  change 7*s/8-4-orbitContact s (center x V X) (row x μ V X) (turnVelocity (n:=n) x μ a V X)≤_
  linarith only [h]

/-- Uniform signed budget for any actual gauge-invariant input. The
remaining variance concerns only the orbit-averaged relative score. -/
theorem coarseDensity_turn_reserve (x : Site 4 n) (μ : Fin 4) (a : Frame) (s : ℝ)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀X,0<W X)
    (hgauge : ∀ g X, W (gaugeAct g X)=W X) (V : Field n) :
    let D := turnWeight (n:=n) x s W V
    let F := scoreMap s (centerMap (n:=n) x V) (turnVelocity (n:=n) x μ a V)
    7*s/8-4-expectation volume D (contactDebit (n:=n) x μ a s V)-covariance volume D F F ≤
      deriv (deriv (fun t=>-Real.log (coarseDensity n s W (turn x μ a V t)))) 0 := by
  dsimp only
  let D := turnWeight (n:=n) x s W V
  let C := contactMap s (centerMap (n:=n) x V) (rowMap (n:=n) x μ V) (turnVelocity (n:=n) x μ a V)
  let G := contactDebit (n:=n) x μ a s V
  let c : C(Field (doubleIndex n),ℝ) := ContinuousMap.const _ (7*s/8-4)
  have hD := turnWeight_pos x s W hW V
  have h := expectation_mono volume D c (C+G) hD (fun X => by
    change 7*s/8-4≤C X+max (7*s/8-4-C X) 0
    linarith only [le_max_left (7*s/8-4-C X) (0:ℝ)])
  have hc : expectation volume D c=7*s/8-4 := by
    rw [←mul_one c]
    unfold c
    rw [expectation_const_mul,expectation_one volume D hD,mul_one]
  rw [hc,expectation_add] at h
  rw [coarseDensity_turn_second (n:=n) x μ a s W hW hgauge V]
  change 7*s/8-4-expectation volume D G-_≤expectation volume D C-_
  linarith only [h]

open WilsonRegionalMinimum (wilsonPrefix wilsonPrefix_pos)

/-- The actual incoming Wilson prior at any prefix depth, with the fixed
kernel width throughout. The outgoing conditional is still to be included
in a joint current-noise reserve. -/
theorem wilson_turn_reserve (n h : ℕ) (β : ℝ)
    (x : Site 4 (doubleIndex n)) (μ : Fin 4) (a : Frame) (V : Field (doubleIndex n)) :
    let s := 4*β
    let W := wilsonPrefix n h β
    let D := turnWeight x s W V
    let F := scoreMap s (centerMap x V) (turnVelocity x μ a V)
    7*s/8-4-expectation volume D (contactDebit x μ a s V)-covariance volume D F F ≤
      deriv (deriv (fun t=>-Real.log (coarseDensity (doubleIndex n) s W (turn x μ a V t)))) 0 := by
  exact coarseDensity_turn_reserve x μ a (4*β) (wilsonPrefix n h β)
    (wilsonPrefix_pos n h β) (WilsonKernelGaugeOrbit.wilsonPrefix_gauge n h β) V

open SU2WilsonAveragedRooted (RootIndex RootConfig rootedSection)
open SU2WilsonAveragedRegional (rootLink rootedSection_depends mem_rootSupport)
open WilsonKernelGaugeOrbit (fillRoots selectedWeight)

private lemma rootedSection_turn (k : ℕ) (V : Field k) (u : RootConfig k)
    (i : RootIndex k) (a : Frame) (t : ℝ) :
    rootedSection k V (Function.update u i (flow a t*u i))=
      turn (rootLink k i).1 (rootLink k i).2 a (rootedSection k V u) t := by
  have hfree (v : RootConfig k) :
      rootedSection k V v (rootLink k i)=v i*WilsonBlockGauge.referenceLift V (rootLink k i) := by
    have h := WilsonRootNoiseBirth.noise_rootLink k V v i
    unfold WilsonRootNoiseBirth.noise at h
    rw [show WilsonBlockGauge.gaugeFix (rootedSection k V v)=rootedSection k V v from
      SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField k _ _] at h
    exact mul_inv_eq_iff_eq_mul.mp h
  funext l
  by_cases hl : l=rootLink k i
  · subst l
    simp only [hfree,Function.update_self,turn,Prod.mk.eta,mul_assoc]
  · have h : turn (rootLink k i).1 (rootLink k i).2 a (rootedSection k V u) t l=
        rootedSection k V u l := by
      unfold turn
      rw [Prod.mk.eta]
      exact Function.update_of_ne hl _ _
    rw [h]
    apply rootedSection_depends
    intro j hj
    have hji : j≠i := fun hji=>hl (((mem_rootSupport k l j).mp hj).symm.trans (congrArg (rootLink k) hji))
    exact Function.update_of_ne hji _ _

/-- A rotation at a selected root changes exactly one row
of the combined incoming center for every value of the current collar.
The outgoing normalized kernel, marks and full complementary Haar law
remain in the selected weight. -/
theorem selectedWeight_turn_orbit (k : ℕ) (s : ℝ)
    (W : C(Field (doubleIndex (doubleIndex k)),ℝ))
    (hgauge : ∀ g X, W (gaugeAct g X)=W X)
    (V : Field k) (S : Finset (RootIndex k)) (M : C(Field (doubleIndex k),ℝ))
    (u : RootConfig k) (i : RootIndex k) (hi : i∈S) (a : Frame) (t : ℝ) :
    let e := rootLink k i
    selectedWeight k s W V S M (Function.update u i (flow a t*u i))=
      ∫b : {j : RootIndex k // j∉S}→SU2,
        let U := rootedSection k V (fillRoots S u b)
        let Uₜ := turn e.1 e.2 a U t
        (∫X : Field (doubleIndex (doubleIndex k)), W X*exteriorWeight e.1 s U X*
          Z s (curve (center e.1 U X) (row e.1 e.2 U X) (-(row e.1 e.2 U X*generator a)) t))*
          density k s (V,Uₜ)*M Uₜ := by
  dsimp only [selectedWeight]
  apply integral_congr_ae
  filter_upwards [] with b
  have hu : fillRoots S (Function.update u i (flow a t*u i)) b=
      Function.update (fillRoots S u b) i (flow a t*fillRoots S u b i) := by
    funext j
    by_cases hji : j=i
    · subst j
      simp [fillRoots,hi]
    · by_cases hj : j∈S <;> simp [fillRoots,hji,hj]
  rw [hu]
  simp only [WilsonRegionalMinimum.currentWeight,ContinuousMap.coe_mk,rootedSection_turn]
  rw [coarseDensity_turn _ _ _ s W hgauge]

end Mettapedia.QuantumTheory.YangMills.WilsonIncomingGaugeResponse
