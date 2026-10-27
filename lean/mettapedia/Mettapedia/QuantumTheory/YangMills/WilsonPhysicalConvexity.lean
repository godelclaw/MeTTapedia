import Mettapedia.QuantumTheory.YangMills.SU2WilsonQuarticModes
import Mettapedia.QuantumTheory.YangMills.WilsonLatticeWindows
import Mettapedia.QuantumTheory.YangMills.WilsonCovariantEnergy
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSmallFieldHessian
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Physical Wilson curvature on regular two-color backgrounds

The original Wilson action is kept on the four-dimensional periodic torus.
A two-color field, modulated only in direction two, separates the signed
commutator Hessian from the positive transverse differences. These are
physical-prior statements; no conditional soft-kernel precision is used.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000
noncomputable section
open Finset Filter
open scoped Classical Quaternion Topology InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonPhysicalConvexity
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates
open SU2WilsonBlockPilot SU2WilsonBlockIntegration SU2WilsonQuarticModes

private lemma axis_neg (i : Fin 3) (t : ℝ) : colorAxis i t= -colorAxis i (-t) := by
  ext j
  simp [colorAxis]; split_ifs <;> simp_all

lemma quaternion_axis2_all (t : ℝ) :
    quaternion (expChart (colorAxis 2 t))=(⟨Real.cos t,Real.sin t,0,0⟩ : ℍ) := by
  by_cases ht : 0≤t
  · exact quaternion_axis2 ht
  · have hneg : 0≤-t := by linarith only [ht]
    calc
      _ = (quaternion (expChart (colorAxis 2 (-t))))⁻¹ := by
        rw [axis_neg 2 t,SU2WilsonAveragedJets.expChart_neg,quaternion_inv]
      _ = star (quaternion (expChart (colorAxis 2 (-t)))) := by
        rw [←quaternion_inv,SU2WilsonAveragedLinearization.quaternion_inv_star]
      _ = _ := by rw [quaternion_axis2 hneg]; ext <;> simp

lemma quaternion_axis1_all (t : ℝ) :
    quaternion (expChart (colorAxis 1 t))=(⟨Real.cos t,0,Real.sin t,0⟩ : ℍ) := by
  by_cases ht : 0≤t
  · exact quaternion_axis1 ht
  · have hneg : 0≤-t := by linarith only [ht]
    calc
      _ = (quaternion (expChart (colorAxis 1 (-t))))⁻¹ := by
        rw [axis_neg 1 t,SU2WilsonAveragedJets.expChart_neg,quaternion_inv]
      _ = star (quaternion (expChart (colorAxis 1 (-t)))) := by
        rw [←quaternion_inv,SU2WilsonAveragedLinearization.quaternion_inv_star]
      _ = _ := by rw [quaternion_axis1 hneg]; ext <;> simp

/-- The exact noncommutative plaquette at two independent color angles. -/
lemma rectangular_commutator (a b : ℝ) :
    potential (expChart (colorAxis 2 a)*expChart (colorAxis 1 b)*
      (expChart (colorAxis 2 a))⁻¹*(expChart (colorAxis 1 b))⁻¹)=
        2*(Real.sin a)^2*(Real.sin b)^2 := by
  have h := commutator_potential_norm (expChart (colorAxis 2 a)) (expChart (colorAxis 1 b))
  rw [quaternion_axis2_all,quaternion_axis1_all] at h
  have he (q : ℍ) : ‖q‖^2=Quaternion.normSq q := by
    rw [pow_two,Quaternion.normSq_eq_norm_mul_self]
  rw [he,Quaternion.normSq_def'] at h
  simp only [Quaternion.re_sub,Quaternion.imI_sub,Quaternion.imJ_sub,Quaternion.imK_sub,
    Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] at h
  nlinarith only [h]

lemma potential_axis2_difference (a b : ℝ) :
    potential (expChart (colorAxis 2 a)*(expChart (colorAxis 2 b))⁻¹)=1-Real.cos (a-b) := by
  rw [Thermal.potential_eq,scalar_eq_quaternion_re,quaternion_mul,
    SU2WilsonAveragedLinearization.quaternion_inv_star,quaternion_axis2_all,quaternion_axis2_all,
    Real.cos_sub]
  simp only [Quaternion.re_mul,Quaternion.re_star,Quaternion.imI_star,
    Quaternion.imJ_star,Quaternion.imK_star]
  ring

lemma potential_axis1_difference (a b : ℝ) :
    potential (expChart (colorAxis 1 a)*(expChart (colorAxis 1 b))⁻¹)=1-Real.cos (a-b) := by
  rw [Thermal.potential_eq,scalar_eq_quaternion_re,quaternion_mul,
    SU2WilsonAveragedLinearization.quaternion_inv_star,quaternion_axis1_all,quaternion_axis1_all,
    Real.cos_sub]
  simp only [Quaternion.re_mul,Quaternion.re_star,Quaternion.imI_star,
    Quaternion.imJ_star,Quaternion.imK_star]
  ring

private lemma axis_smul (i : Fin 3) (t u : ℝ) :
    t • colorAxis i u=colorAxis i (t*u) := by
  ext j
  simp [colorAxis]

private lemma axis2_add (a b : ℝ) :
    expChart (colorAxis 2 (a+b))=expChart (colorAxis 2 a)*expChart (colorAxis 2 b) := by
  apply quaternion_injective
  rw [quaternion_mul,quaternion_axis2_all,quaternion_axis2_all,quaternion_axis2_all]
  apply Quaternion.ext <;> simp [Real.cos_add,Real.sin_add] <;> ring

private lemma axis1_add (a b : ℝ) :
    expChart (colorAxis 1 (a+b))=expChart (colorAxis 1 a)*expChart (colorAxis 1 b) := by
  apply quaternion_injective
  rw [quaternion_mul,quaternion_axis1_all,quaternion_axis1_all,quaternion_axis1_all]
  apply Quaternion.ext <;> simp [Real.cos_add,Real.sin_add] <;> ring

/-- The signed commutator response includes the direct nonlinear contact. -/
lemma balanced_commutator (a t : ℝ) :
    potential (expChart (colorAxis 2 (a+t))*expChart (colorAxis 1 (a-t))*
      (expChart (colorAxis 2 (a+t)))⁻¹*(expChart (colorAxis 1 (a-t)))⁻¹)=
        2*((Real.sin a)^2-(Real.sin t)^2)^2 := by
  have hp : Real.sin (a+t)*Real.sin (a-t)=(Real.sin a)^2-(Real.sin t)^2 := by
    rw [Real.sin_add,Real.sin_sub]
    nlinarith only [congrArg (fun u : ℝ=>u*(Real.sin a)^2) (Real.sin_sq_add_cos_sq t),
      congrArg (fun u : ℝ=>u*(Real.sin t)^2) (Real.sin_sq_add_cos_sq a)]
  rw [rectangular_commutator]
  calc
    _=2*(Real.sin (a+t)*Real.sin (a-t))^2 := by ring
    _=_ := by rw [hp]

lemma balanced_commutator_second (a : ℝ) :
    deriv (deriv (fun t : ℝ=>2*((Real.sin a)^2-(Real.sin t)^2)^2)) 0=
      -8*(Real.sin a)^2 := by
  have hfirst (t : ℝ) :
      deriv (fun s : ℝ=>2*((Real.sin a)^2-(Real.sin s)^2)^2) t=
        -8*((Real.sin a)^2-(Real.sin t)^2)*Real.sin t*Real.cos t := by
    have hh := (((hasDerivAt_const t ((Real.sin a)^2)).sub
      ((Real.hasDerivAt_sin t).pow 2)).pow 2).const_mul 2
    have hd : HasDerivAt (fun s : ℝ=>2*((Real.sin a)^2-(Real.sin s)^2)^2)
        (-8*((Real.sin a)^2-(Real.sin t)^2)*Real.sin t*Real.cos t) t := by
      apply hh.congr_deriv
      simp only [Pi.sub_apply,Pi.pow_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat]
      ring
    exact hd.deriv
  rw [show deriv (fun s : ℝ=>2*((Real.sin a)^2-(Real.sin s)^2)^2)=
    (fun t : ℝ=> -8*((Real.sin a)^2-(Real.sin t)^2)*Real.sin t*Real.cos t) from funext hfirst]
  have hh := (((((hasDerivAt_const 0 ((Real.sin a)^2)).sub
    ((Real.hasDerivAt_sin 0).pow 2)).const_mul (-8)).mul
      (Real.hasDerivAt_sin 0)).mul (Real.hasDerivAt_cos 0))
  have hd : HasDerivAt (fun t : ℝ=>
      -8*((Real.sin a)^2-(Real.sin t)^2)*Real.sin t*Real.cos t) (-8*(Real.sin a)^2) 0 := by
    apply hh.congr_deriv
    simp
  exact hd.deriv

/-- The actual plaquette Hessian is negative along this affine color-angle
curve whenever the sine of the background angle is nonzero. -/
lemma balanced_commutator_second_neg {a : ℝ} (ha : Real.sin a≠0) :
    deriv (deriv (fun t : ℝ=>
      potential (expChart (colorAxis 2 (a+t))*expChart (colorAxis 1 (a-t))*
      (expChart (colorAxis 2 (a+t)))⁻¹*(expChart (colorAxis 1 (a-t)))⁻¹))) 0<0 := by
  simp_rw [balanced_commutator]
  rw [balanced_commutator_second]
  nlinarith only [sq_pos_of_ne_zero ha]

/-- Fine logarithms in two different colors, with a profile depending
only on the transverse coordinate. -/
def profileLogField (n : ℕ) (a t : ℝ) (h : ZMod (n+3) → ℝ) : Link 4 n → Vector :=
  fun l=>if l.2=0 then colorAxis 2 (a+t*h (l.1 2)) else
    if l.2=1 then colorAxis 1 (a-t*h (l.1 2)) else 0

def profileField (n : ℕ) (a t : ℝ) (h : ZMod (n+3) → ℝ) : Link 4 n → SU2 :=
  fun l=>expChart (profileLogField n a t h l)

/-- The affine logarithmic direction used by the physical test. -/
def profileDirection (n : ℕ) (h : ZMod (n+3) → ℝ) : Link 4 n → Vector :=
  fun l=>if l.2=0 then colorAxis 2 (h (l.1 2)) else
    if l.2=1 then colorAxis 1 (-h (l.1 2)) else 0

lemma profile_affine (n : ℕ) (a t : ℝ) (h : ZMod (n+3) → ℝ) (l : Link 4 n) :
    profileLogField n a t h l=profileLogField n a 0 h l+t • profileDirection n h l := by
  unfold profileLogField profileDirection
  split_ifs <;> ext j <;> simp [colorAxis] <;> split_ifs <;> simp_all <;> ring

/-- Since each direction is parallel to its background color, the affine
logarithmic test is also the actual left-exponential group curve. -/
lemma profile_geodesic (n : ℕ) (a t : ℝ) (h : ZMod (n+3) → ℝ) (l : Link 4 n) :
    profileField n a t h l=
      expChart (t • profileDirection n h l)*profileField n a 0 h l := by
  unfold profileField profileLogField profileDirection
  split_ifs
  · simp only [zero_mul,add_zero,axis_smul]
    rw [add_comm a,axis2_add]
  · simp only [zero_mul,sub_zero,axis_smul]
    rw [show a-t*h (l.1 2)=t*(-h (l.1 2))+a by ring,axis1_add]
  · simp

/-- Each nonzero component is parallel to its background color and
constant along its own link direction. Thus its covariant divergence
vanishes, before choosing the transverse profile. -/
lemma profileDirection_backward_fixed (n : ℕ) (a : ℝ) (h : ZMod (n+3) → ℝ) (μ : Fin 4) :
    WilsonCovariantEnergy.backward (profileField n a 0 h) μ
      (fun x=>imaginary (profileDirection n h (x,μ)))=
        (fun x=>imaginary (profileDirection n h (x,μ))) := by
  funext x
  fin_cases μ <;>
    simp [-quaternion_expChart,WilsonCovariantEnergy.backward,profileField,profileLogField,profileDirection,step]
  all_goals
    simp only [quaternion_axis2_all,quaternion_axis1_all]
    apply Quaternion.ext <;> simp [imaginary,colorAxis]
  all_goals nlinarith only [congrArg (fun u : ℝ=>u*h (x 2)) (Real.sin_sq_add_cos_sq a)]

/-- The test direction is orthogonal to every infinitesimal periodic gauge
variation for the actual nonflat background connection. -/
lemma profileDirection_gauge_orthogonal (n : ℕ) (a : ℝ) (h : ZMod (n+3) → ℝ)
    (φ : Site 4 n → ℍ) :
    (∑μ : Fin 4,WilsonCovariantEnergy.pairing
      (fun x=>imaginary (profileDirection n h (x,μ)))
      (WilsonCovariantEnergy.plus (profileField n a 0 h) μ φ))=0 := by
  apply sum_eq_zero
  intro μ _
  rw [WilsonCovariantEnergy.plus,WilsonCovariantEnergy.pairing_sub_right,
    ←WilsonCovariantEnergy.pairing_backward,profileDirection_backward_fixed,sub_self]

lemma profile_plane01 (n : ℕ) (a t : ℝ) (h : ZMod (n+3) → ℝ) (x : Site 4 n) :
    potential (holonomy (fun i=>profileField n a t h (linkAt (x,⟨(0,1),by decide⟩) i)))=
      2*((Real.sin a)^2-(Real.sin (t*h (x 2)))^2)^2 := by
  simpa [profileField,profileLogField,holonomy,linkAt,step] using
      balanced_commutator a (t*h (x 2))

lemma profile_plane02 (n : ℕ) (a t : ℝ) (h : ZMod (n+3) → ℝ) (x : Site 4 n) :
    potential (holonomy (fun i=>profileField n a t h (linkAt (x,⟨(0,2),by decide⟩) i)))=
      1-Real.cos (t*(h (x 2)-h (x 2+1))) := by
  simpa [profileField,profileLogField,holonomy,linkAt,step,
    show (a+t*h (x 2))-(a+t*h (x 2+1))=t*(h (x 2)-h (x 2+1)) by ring] using
      potential_axis2_difference (a+t*h (x 2)) (a+t*h (x 2+1))

lemma profile_plane12 (n : ℕ) (a t : ℝ) (h : ZMod (n+3) → ℝ) (x : Site 4 n) :
    potential (holonomy (fun i=>profileField n a t h (linkAt (x,⟨(1,2),by decide⟩) i)))=
      1-Real.cos (t*(h (x 2)-h (x 2+1))) := by
  simpa [profileField,profileLogField,holonomy,linkAt,step,
    show (a-t*h (x 2))-(a-t*h (x 2+1))= -(t*(h (x 2)-h (x 2+1))) by ring] using
      potential_axis1_difference (a-t*h (x 2)) (a-t*h (x 2+1))

lemma profile_plane_sum (n : ℕ) (a t : ℝ) (h : ZMod (n+3) → ℝ) (x : Site 4 n) :
    (∑p : Plane 4,potential (holonomy (fun i=>profileField n a t h (linkAt (x,p) i))))=
      2*((Real.sin a)^2-(Real.sin (t*h (x 2)))^2)^2+
        2*(1-Real.cos (t*(h (x 2)-h (x 2+1)))) := by
  rw [WilsonMaxwellBlock.PathBlock.sum_plane_four,profile_plane01,profile_plane02,profile_plane12]
  simp [profileField,profileLogField,holonomy,linkAt,step,Thermal.potential_eq]
  ring

private lemma sum_site_transverse (n : ℕ) (f : ZMod (n+3) → ℝ) :
    (∑x : Site 4 n,f (x 2))=(n+3:ℝ)^3*∑z : ZMod (n+3),f z := by
  have h := WilsonLatticeWindows.sum_product n (fun i z=>if i=2 then f z else 1)
  simpa [Fin.prod_univ_four,mul_pow,pow_succ,mul_comm,mul_left_comm,mul_assoc] using h

/-- Exact reduction of the full four-dimensional Wilson action, including
both transverse plaquette families. No dimensional action is substituted. -/
theorem profile_action (n : ℕ) (a t : ℝ) (h : ZMod (n+3) → ℝ) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (profileField n a t h)=
      (n+3:ℝ)^3*∑z : ZMod (n+3),
        (2*((Real.sin a)^2-(Real.sin (t*h z))^2)^2+
          2*(1-Real.cos (t*(h z-h (z+1))))) := by
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply,Fintype.sum_prod_type]
  simp_rw [profile_plane_sum]
  exact sum_site_transverse n (fun z=>2*((Real.sin a)^2-(Real.sin (t*h z))^2)^2+
    2*(1-Real.cos (t*(h z-h (z+1)))))

private lemma second_eq_iterated (f : ℝ → ℝ) : deriv (deriv f)=iteratedDeriv 2 f := by
  simp only [iteratedDeriv_succ,iteratedDeriv_zero]

private lemma transverse_second (d : ℝ) :
    deriv (deriv (fun t : ℝ=>2*(1-Real.cos (t*d)))) 0=2*d^2 := by
  have hfirst (t : ℝ) : deriv (fun s : ℝ=>2*(1-Real.cos (s*d))) t=
      2*Real.sin (t*d)*d := by
    have hd := ((hasDerivAt_const t (1:ℝ)).sub
      (((hasDerivAt_id t).mul_const d).cos)).const_mul 2
    convert hd.deriv using 1 <;> (try dsimp only [Pi.sub_apply,id_eq]) <;> ring
  rw [show deriv (fun t : ℝ=>2*(1-Real.cos (t*d)))=
    (fun t : ℝ=>2*Real.sin (t*d)*d) from funext hfirst]
  have hd := ((((hasDerivAt_id 0).mul_const d).sin).const_mul 2).mul_const d
  convert hd.deriv using 1 <;> (try simp only [id_eq,zero_mul,Real.cos_zero]) <;> ring

private lemma scalar_profile_second (a u v : ℝ) :
    deriv (deriv (fun t : ℝ=>
      2*((Real.sin a)^2-(Real.sin (t*u))^2)^2+2*(1-Real.cos (t*v)))) 0=
      -8*(Real.sin a)^2*u^2+2*v^2 := by
  rw [second_eq_iterated]
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  have hb := congrFun (iteratedDeriv_comp_const_mul (n:=2)
    (show ContDiff ℝ 2 (fun t : ℝ=>2*((Real.sin a)^2-(Real.sin t)^2)^2) by fun_prop) u) 0
  simp only [mul_zero,iteratedDeriv_succ,iteratedDeriv_zero,balanced_commutator_second] at hb
  have hb' : deriv (deriv (fun t : ℝ=>2*((Real.sin a)^2-(Real.sin (t*u))^2)^2)) 0=
      u^2*(-8*(Real.sin a)^2) := by simpa only [mul_comm] using hb
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,hb',transverse_second]
  ring

/-- The true Wilson second derivative: a negative non-Abelian contact plus
positive transverse differences, with the exact four-dimensional volume. -/
theorem profile_action_second (n : ℕ) (a : ℝ) (h : ZMod (n+3) → ℝ) :
    deriv (deriv (fun t : ℝ=>SU2WilsonAssembly.ScaleTwo.totalAction n
      (profileField n a t h))) 0=
        (n+3:ℝ)^3*(-8*(Real.sin a)^2*(∑z : ZMod (n+3),(h z)^2)+
          2*∑z : ZMod (n+3),(h z-h (z+1))^2) := by
  simp_rw [profile_action]
  rw [second_eq_iterated]
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_fun_sum (fun _ _=>by fun_prop)]
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,scalar_profile_second,
    Finset.sum_add_distrib,←Finset.mul_sum]

/-- A mean-zero physical transverse profile made from a finite tent. -/
def centeredTent (n R : ℕ) (z : ZMod (n+3)) : ℝ :=
  WilsonLatticeWindows.tent n R z-(R:ℝ)^2/(n+3:ℝ)

lemma centeredTent_mean {n R : ℕ} (hR : R≤n+3) :
    (∑z : ZMod (n+3),centeredTent n R z)=0 := by
  simp only [centeredTent,Finset.sum_sub_distrib,WilsonLatticeWindows.sum_tent hR,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  have hL : (n+3:ℝ)≠0 := by positivity
  push_cast
  field_simp
  ring

lemma centeredTent_mass {n R : ℕ} (hR : R≤n+3) :
    (∑z : ZMod (n+3),(centeredTent n R z)^2)=
      WilsonLatticeWindows.tentMass n R-(R:ℝ)^4/(n+3:ℝ) := by
  have he (z : ZMod (n+3)) : (centeredTent n R z)^2=
      (WilsonLatticeWindows.tent n R z)^2-
        2*((R:ℝ)^2/(n+3:ℝ))*WilsonLatticeWindows.tent n R z+
          ((R:ℝ)^2/(n+3:ℝ))^2 := by unfold centeredTent;ring
  simp_rw [he]
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,WilsonLatticeWindows.sum_tent hR,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul,WilsonLatticeWindows.tentMass]
  have hL : (n+3:ℝ)≠0 := by positivity
  push_cast
  field_simp
  ring

lemma centeredTent_energy (n R : ℕ) :
    (∑z : ZMod (n+3),(centeredTent n R z-centeredTent n R (z+1))^2)=
      WilsonLatticeWindows.tentBoundary n R := by
  unfold centeredTent WilsonLatticeWindows.tentBoundary
  apply sum_congr rfl
  intro z _
  ring

lemma centeredTent_mass_lower {n R : ℕ} (hR : 4*R≤n+3) (hpos : 0<R) :
    (R:ℝ)^3/4≤∑z : ZMod (n+3),(centeredTent n R z)^2 := by
  have hRN : R≤n+3 := by omega
  rw [centeredTent_mass hRN]
  have hm := WilsonLatticeWindows.tentMass_lower hRN hpos
  have hL : 0<(n+3:ℝ) := by positivity
  have hcast : 4*(R:ℝ)≤(n+3:ℝ) := by exact_mod_cast hR
  have hRp : 0≤(R:ℝ)^3 := by positivity
  have hpay : (R:ℝ)^4/(n+3:ℝ)≤(R:ℝ)^3/4 := by
    apply (div_le_iff₀ hL).2
    nlinarith only [mul_le_mul_of_nonneg_right hcast hRp]
  linarith

/-- Slow mean-zero modes have negative Wilson Hessian at every nonzero
angle when their transverse scale is sufficiently large. -/
theorem centeredTent_action_second_neg {n R : ℕ} {a : ℝ}
    (hR : 4*R≤n+3) (hpos : 0<R) (hscale : 2<(Real.sin a)^2*(R:ℝ)^2) :
    deriv (deriv (fun t : ℝ=>SU2WilsonAssembly.ScaleTwo.totalAction n
      (profileField n a t (centeredTent n R)))) 0<0 := by
  rw [profile_action_second,centeredTent_energy]
  have hm := centeredTent_mass_lower hR hpos
  have he := WilsonLatticeWindows.tentBoundary_upper (by omega : R≤n+3)
  have hRp : 0<(R:ℝ) := by exact_mod_cast hpos
  have hcontact := mul_le_mul_of_nonneg_left hm (sq_nonneg (Real.sin a))
  have hneg : -8*(Real.sin a)^2*(∑z : ZMod (n+3),(centeredTent n R z)^2)+
      2*WilsonLatticeWindows.tentBoundary n R<0 := by
    nlinarith only [hcontact,he,mul_lt_mul_of_pos_right hscale hRp]
  exact mul_neg_of_pos_of_neg (by positivity) hneg

lemma profile_base_potential_le (n : ℕ) (a : ℝ) (h : ZMod (n+3) → ℝ)
    (p : Plaquette 4 n) :
    potential (holonomy (fun i=>profileField n a 0 h (linkAt p i)))≤2*(Real.sin a)^4 := by
  have hh := single_le_sum (s:=univ)
    (f:=fun b : Plane 4=>potential (holonomy (fun i=>profileField n a 0 h (linkAt (p.1,b) i))))
    (fun b _=>(potential_bounds _).1) (mem_univ p.2)
  rw [profile_plane_sum] at hh
  simpa only [zero_mul,Real.sin_zero,Real.cos_zero,zero_pow (by decide : 2≠0),
    sub_zero,sub_self,mul_zero,add_zero,←pow_mul] using hh

lemma profile_base_chord_le (n : ℕ) (a : ℝ) (h : ZMod (n+3) → ℝ)
    (p : Plaquette 4 n) :
    ‖quaternion (holonomy (fun i=>profileField n a 0 h (linkAt p i)))-1‖≤2*a^2 := by
  have hh := norm_quaternion_sub_one_sq
    (holonomy (fun i=>profileField n a 0 h (linkAt p i)))
  have hp := profile_base_potential_le n a h p
  have hs : (Real.sin a)^2≤a^2 := Real.sin_sq_le_sq
  have hn := norm_nonneg (quaternion (holonomy (fun i=>profileField n a 0 h (linkAt p i)))-1)
  have hchord : ‖quaternion (holonomy (fun i=>profileField n a 0 h (linkAt p i)))-1‖≤
      2*(Real.sin a)^2 := by nlinarith only [hh,hp,sq_nonneg (Real.sin a)]
  linarith only [hchord,hs]

lemma profile_base_norm (n : ℕ) {a : ℝ} (ha : 0≤a) (h : ZMod (n+3) → ℝ)
    (l : Link 4 n) : ‖profileLogField n a 0 h l‖≤a := by
  unfold profileLogField
  split_ifs <;> simp only [zero_mul,add_zero,sub_zero,norm_colorAxis,abs_of_nonneg ha,norm_zero] <;> first | exact le_refl a | exact ha


lemma profileDirection_mass (n : ℕ) (h : ZMod (n+3) → ℝ) :
    (∑l : Link 4 n,‖profileDirection n h l‖^2)=
      2*(n+3:ℝ)^3*∑z : ZMod (n+3),(h z)^2 := by
  rw [Fintype.sum_prod_type]
  simp only [profileDirection,Fin.sum_univ_four,Fin.isValue,↓reduceIte,
    norm_colorAxis,abs_neg,sq_abs,norm_zero,Fin.reduceEq,zero_pow (by decide : 2≠0),add_zero]
  have he (x : Site 4 n) : (h (x 2))^2+(h (x 2))^2=2*(h (x 2))^2 := by ring
  simp_rw [he]
  rw [←mul_sum,sum_site_transverse n (fun z=>(h z)^2)]
  ring

/-- Scalar centering removes the ordinary harmonic component of the
whole link direction, in all three colors. -/
lemma profileDirection_mean {n : ℕ} (h : ZMod (n+3) → ℝ)
    (hmean : (∑z : ZMod (n+3),h z)=0) :
    ∀c : Fin 3,(∑l : Link 4 n,profileDirection n h l c)=0 := by
  intro c
  simp only [Fintype.sum_prod_type,Fin.sum_univ_four,profileDirection,Fin.isValue,↓reduceIte,
    colorAxis,PiLp.single_apply,PiLp.zero_apply,Fin.reduceEq,add_zero]
  have hh := sum_site_transverse n h
  rw [hmean,mul_zero] at hh
  by_cases hc2 : c=2
  · subst c
    simpa using hh
  · by_cases hc1 : c=1
    · subst c
      simpa only [hc2,ite_false,ite_true,zero_add,Finset.sum_neg_distrib,neg_eq_zero] using hh
    · simp [hc2,hc1]

/-- The exact logarithmic Haar Jacobian is included in the original
Wilson Hamiltonian on the product exponential chart. -/
def profileLogHamiltonian (n : ℕ) (β a t : ℝ) (h : ZMod (n+3) → ℝ) : ℝ :=
  β*SU2WilsonAssembly.ScaleTwo.totalAction n (profileField n a t h)+
    ∑l : Link 4 n,haarPotential (profileLogField n a t h l)

private lemma profile_haar_function (n : ℕ) (a : ℝ) (h : ZMod (n+3) → ℝ) (l : Link 4 n) :
    (fun t : ℝ=>haarPotential (profileLogField n a t h l))=
      (fun t : ℝ=>haarPotential (profileLogField n a 0 h l+t • profileDirection n h l)) := by
  funext t
  rw [profile_affine]

private lemma profile_haar_regular (n : ℕ) {a : ℝ} (ha : 0≤a) (ha1 : a≤1)
    (h : ZMod (n+3) → ℝ) (l : Link 4 n) :
    ContDiffAt ℝ 2 (fun t : ℝ=>haarPotential (profileLogField n a t h l)) 0 := by
  rw [profile_haar_function]
  exact SU2WilsonAveragedSmallFieldHessian.haarPotential_ray_regular
    ((profile_base_norm n ha h l).trans ha1) _

/-- Haar contacts are bounded in counting mass; they cannot hide an
unbounded negative term proportional to the inverse coupling. -/
lemma profile_haar_second_le (n : ℕ) {a : ℝ} (ha : 0≤a) (ha1 : a≤1)
    (h : ZMod (n+3) → ℝ) :
    deriv (deriv (fun t : ℝ=>∑l : Link 4 n,haarPotential (profileLogField n a t h l))) 0≤
      64*Real.exp 2*(∑l : Link 4 n,‖profileDirection n h l‖^2) := by
  rw [SU2WilsonAveragedSmallFieldHessian.deriv2_sum _ (fun l=>profile_haar_regular n ha ha1 h l)]
  calc
    _≤∑l : Link 4 n,64*Real.exp 2*‖profileDirection n h l‖^2 := by
      apply sum_le_sum
      intro l _
      apply (le_abs_self _).trans
      rw [profile_haar_function]
      exact SU2WilsonAveragedSmallFieldHessian.haarPotential_ray_second_bound
        ((profile_base_norm n ha h l).trans ha1) _
    _=_ := (mul_sum ..).symm

lemma profileLogHamiltonian_second_le (n : ℕ) (β : ℝ) {a : ℝ}
    (ha : 0≤a) (ha1 : a≤1) (h : ZMod (n+3) → ℝ) :
    deriv (deriv (fun t : ℝ=>profileLogHamiltonian n β a t h)) 0≤
      β*((n+3:ℝ)^3*(-8*(Real.sin a)^2*(∑z : ZMod (n+3),(h z)^2)+
        2*∑z : ZMod (n+3),(h z-h (z+1))^2))+
      128*Real.exp 2*(n+3:ℝ)^3*(∑z : ZMod (n+3),(h z)^2) := by
  have hS : ContDiffAt ℝ 2 (fun t : ℝ=>
      SU2WilsonAssembly.ScaleTwo.totalAction n (profileField n a t h)) 0 := by
    simp_rw [profile_action]
    fun_prop
  have hJ := ContDiffAt.sum (s:=univ) (fun l _=>profile_haar_regular n ha ha1 h l)
  simp only [profileLogHamiltonian]
  rw [SU2WilsonAveragedNormalizerHessian.deriv_deriv_add_of_contDiffAt
    (contDiffAt_const.mul hS) hJ,SU2WilsonAveragedSmallFieldHessian.deriv2_const_mul,
    profile_action_second]
  have hh := profile_haar_second_le n ha ha1 h
  rw [profileDirection_mass] at hh
  nlinarith only [hh]

/-- Negative physical Wilson curvature survives the exact product-Haar
Jacobian. No conditional kernel or generated law is substituted. -/
theorem centeredTent_logHamiltonian_second_neg {n R : ℕ} {a β : ℝ}
    (ha : 0≤a) (ha1 : a≤1) (hR : 4*R≤n+3) (hpos : 0<R)
    (hscale : 4≤(Real.sin a)^2*(R:ℝ)^2)
    (hβ : 64*Real.exp 2<β*(Real.sin a)^2) :
    deriv (deriv (fun t : ℝ=>profileLogHamiltonian n β a t (centeredTent n R))) 0<0 := by
  let m := ∑z : ZMod (n+3),(centeredTent n R z)^2
  have hm := centeredTent_mass_lower hR hpos
  have hRp : 0<(R:ℝ) := by exact_mod_cast hpos
  have hmp : 0<m := lt_of_lt_of_le (by positivity) hm
  have he := WilsonLatticeWindows.tentBoundary_upper (by omega : R≤n+3)
  have hcontact := mul_le_mul_of_nonneg_left hm (sq_nonneg (Real.sin a))
  have hlarge := mul_le_mul_of_nonneg_right hscale hRp.le
  have henergy : WilsonLatticeWindows.tentBoundary n R≤2*(Real.sin a)^2*m := by
    dsimp only [m]
    nlinarith only [hcontact,hlarge,he]
  have hβp : 0<β := by
    by_contra hh
    have hh' := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hh) (sq_nonneg (Real.sin a))
    linarith [Real.exp_pos (2:ℝ)]
  have hb := profileLogHamiltonian_second_le n β ha ha1 (centeredTent n R)
  rw [centeredTent_energy] at hb
  have hpay := mul_le_mul_of_nonneg_left henergy hβp.le
  have hstrict := mul_lt_mul_of_pos_right hβ hmp
  have hL : 0<(n+3:ℝ)^3 := by positivity
  have hz : β*(-8*(Real.sin a)^2*m+2*WilsonLatticeWindows.tentBoundary n R)+
      128*Real.exp 2*m<0 := by
    nlinarith only [hpay,hstrict,mul_pos (Real.exp_pos (2:ℝ)) hmp]
  have hh := mul_neg_of_pos_of_neg hL hz
  apply lt_of_le_of_lt hb
  dsimp only [m] at hh
  nlinarith only [hh]

private lemma quiet_parameters {r : ℝ} (hr : 0<r) :
    ∃ (R : ℕ) (a : ℝ),0<a ∧ a≤r ∧ a≤1 ∧ 0<R ∧
      4≤(Real.sin a)^2*(R:ℝ)^2 := by
  let a := min r (min 1 (Real.pi/2))
  have ha : 0<a := lt_min hr (lt_min zero_lt_one (half_pos Real.pi_pos))
  have hapi : a<Real.pi := (min_le_right _ _).trans_lt
    ((min_le_right _ _).trans_lt (by linarith [Real.pi_pos]))
  have hs : 0<(Real.sin a)^2 := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi ha hapi)
  obtain ⟨R,hR⟩ := exists_nat_gt (4/(Real.sin a)^2+1)
  have hdiv : 0<4/(Real.sin a)^2 := div_pos (by norm_num) hs
  have hRone : 1<(R:ℝ) := by linarith only [hR,hdiv]
  have hRp : 0<R := by exact_mod_cast (lt_trans zero_lt_one hRone)
  have hlarge : 4/(Real.sin a)^2<(R:ℝ) := by linarith only [hR]
  have hprod : 4<(Real.sin a)^2*(R:ℝ) := by
    have hh := (div_lt_iff₀ hs).mp hlarge
    nlinarith only [hh]
  have hscale : 4≤(Real.sin a)^2*(R:ℝ)^2 := by
    have hh := mul_lt_mul_of_pos_left (show (R:ℝ)<(R:ℝ)^2 by nlinarith only [hRone]) hs
    linarith only [hh,hprod]
  exact ⟨R,a,ha,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),hRp,hscale⟩

/-- Arbitrarily small link logarithms contain a slow, mean-zero transverse
profile on the actual even fine tori with negative true Wilson Hessian.
The curve is both affine in link logarithms and the actual left-exponential group curve. -/
theorem exists_quiet_negative_profile {r : ℝ} (hr : 0<r) :
    ∃ (n R : ℕ) (a : ℝ),0<a ∧ a≤r ∧ 4*R≤doubleIndex n+3 ∧ 0<R ∧
      (∑z : ZMod (doubleIndex n+3),centeredTent (doubleIndex n) R z)=0 ∧
      (∀l : Link 4 (doubleIndex n),‖profileLogField (doubleIndex n) a 0 (centeredTent (doubleIndex n) R) l‖≤r) ∧
      deriv (deriv (fun t : ℝ=>SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)
        (profileField (doubleIndex n) a t (centeredTent (doubleIndex n) R)))) 0<0 := by
  obtain ⟨R,a,ha,har,_ha1,hRp,hscale⟩ := quiet_parameters hr
  refine ⟨2*R,R,a,ha,har,by simp [doubleIndex];omega,hRp,
    centeredTent_mean (by simp [doubleIndex];omega),?_,?_⟩
  · intro l
    exact (profile_base_norm _ ha.le _ l).trans har
  · exact centeredTent_action_second_neg (by simp [doubleIndex];omega) hRp (by linarith only [hscale])

/-- Even the exact product-Haar log density has negative physical
curvature on arbitrarily quiet backgrounds in the actual even torus family.
All parameters are concrete finite-volume Wilson data; no later generated measure is postulated. -/
theorem exists_quiet_negative_logHamiltonian {r : ℝ} (hr : 0<r) :
    ∃ (n R : ℕ) (a β : ℝ),0<a ∧ a≤r ∧ 0<β ∧
      (∑z : ZMod (doubleIndex n+3),centeredTent (doubleIndex n) R z)=0 ∧
      (∀l : Link 4 (doubleIndex n),‖profileLogField (doubleIndex n) a 0 (centeredTent (doubleIndex n) R) l‖≤r) ∧
      (∀p : Plaquette 4 (doubleIndex n),‖quaternion (holonomy
        (fun i=>profileField (doubleIndex n) a 0 (centeredTent (doubleIndex n) R) (linkAt p i)))-1‖≤2*r^2) ∧
      deriv (deriv (fun t : ℝ=>profileLogHamiltonian (doubleIndex n) β a t (centeredTent (doubleIndex n) R))) 0<0 := by
  obtain ⟨R,a,ha,har,ha1,hRp,hscale⟩ := quiet_parameters hr
  have hs : 0<(Real.sin a)^2 := by
    by_contra hn
    have hs0 : (Real.sin a)^2=0 := le_antisymm (le_of_not_gt hn) (sq_nonneg _)
    rw [hs0,zero_mul] at hscale
    norm_num at hscale
  let β := (64*Real.exp 2+1)/(Real.sin a)^2
  have hβp : 0<β := div_pos (by positivity) hs
  have hβ : 64*Real.exp 2<β*(Real.sin a)^2 := by
    dsimp only [β]
    rw [div_mul_cancel₀ _ hs.ne']
    linarith
  refine ⟨2*R,R,a,β,ha,har,hβp,
    centeredTent_mean (by simp [doubleIndex];omega),?_,?_,?_⟩
  · intro l
    exact (profile_base_norm _ ha.le _ l).trans har
  · intro p
    have hh := profile_base_chord_le (doubleIndex (2*R)) a (centeredTent (doubleIndex (2*R)) R) p
    have hsq := (sq_le_sq₀ ha.le hr.le).mpr har
    linarith only [hh,hsq]
  · exact centeredTent_logHamiltonian_second_neg ha.le ha1 (by simp [doubleIndex];omega) hRp hscale hβ

private lemma thermal_coupling_contact {a : ℝ} (ha : 0<a) (ha1 : a≤1)
    (haq : a≤1/(64*Real.exp 1)) :
    64*Real.exp 2<(1/a^4)*(Real.sin a)^2 := by
  have ha3 : a^3≤a := by
    calc
      a^3=a^2*a := by ring
      _≤1*a := mul_le_mul_of_nonneg_right (pow_le_one₀ ha.le ha1) ha.le
      _=a := one_mul a
  have hs : a/2≤Real.sin a := by nlinarith only [Real.sin_ge_sub_cube ha.le,ha3,ha]
  have hs2 : a^2/4≤(Real.sin a)^2 := by
    have hh := pow_le_pow_left₀ (by positivity : (0:ℝ)≤a/2) hs 2
    nlinarith only [hh]
  have hatop := (le_div_iff₀ (by positivity : (0:ℝ)<64*Real.exp 1)).mp haq
  have hsquare := (sq_le_sq₀ (by positivity : (0:ℝ)≤a*(64*Real.exp 1))
    (by norm_num : (0:ℝ)≤1)).mpr hatop
  have he : Real.exp 2=(Real.exp 1)^2 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add,pow_two]
  have heps : 256*Real.exp 2*a^2<1 := by
    rw [he]
    nlinarith only [hsquare]
  have hc : 64*Real.exp 2*a^4<a^2/4 := by
    have hh := mul_lt_mul_of_pos_right heps (sq_pos_of_pos ha)
    nlinarith only [hh]
  calc
    _<(Real.sin a)^2/a^4 := (lt_div_iff₀ (pow_pos ha 4)).mpr (hc.trans_le hs2)
    _=_ := by ring

/-- The nonconvexity witness can lie inside the thermal curvature radius
`2 / sqrt β`, with the explicit weak-coupling choice `β = a⁻⁴`. -/
theorem exists_thermal_quiet_negative_logHamiltonian {r : ℝ} (hr : 0<r) :
    ∃ (n R : ℕ) (a β : ℝ),0<a ∧ a≤r ∧ 0<β ∧ β=1/a^4 ∧
      (∑z : ZMod (doubleIndex n+3),centeredTent (doubleIndex n) R z)=0 ∧
      (∀l : Link 4 (doubleIndex n),
        ‖profileLogField (doubleIndex n) a 0 (centeredTent (doubleIndex n) R) l‖≤r) ∧
      (∀p : Plaquette 4 (doubleIndex n),‖quaternion (holonomy
        (fun i=>profileField (doubleIndex n) a 0 (centeredTent (doubleIndex n) R)
          (linkAt p i)))-1‖≤2/Real.sqrt β) ∧
      deriv (deriv (fun t : ℝ=>profileLogHamiltonian (doubleIndex n) β a t
        (centeredTent (doubleIndex n) R))) 0<0 := by
  have hquiet : 0<min r (1/(64*Real.exp 1)) := lt_min hr (by positivity)
  obtain ⟨R,a,ha,har,ha1,hRp,hscale⟩ := quiet_parameters hquiet
  have haq : a≤1/(64*Real.exp 1) := har.trans (min_le_right _ _)
  have har' : a≤r := har.trans (min_le_left _ _)
  let β := 1/a^4
  have hβp : 0<β := by dsimp only [β];positivity
  have hβ := thermal_coupling_contact ha ha1 haq
  have hroot : Real.sqrt β=1/a^2 := by
    dsimp only [β]
    rw [Real.sqrt_div (by norm_num),Real.sqrt_one,show a^4=(a^2)^2 by ring,Real.sqrt_sq (sq_nonneg a)]
  have htheta : 2/Real.sqrt β=2*a^2 := by
    rw [hroot]
    field_simp [ha.ne']
  refine ⟨2*R,R,a,β,ha,har',hβp,rfl,
    centeredTent_mean (by simp [doubleIndex];omega),?_,?_,?_⟩
  · intro l
    exact (profile_base_norm _ ha.le _ l).trans har'
  · intro p
    rw [htheta]
    exact profile_base_chord_le _ a _ p
  · exact centeredTent_logHamiltonian_second_neg ha.le ha1
      (by simp [doubleIndex];omega) hRp hscale hβ

end Mettapedia.QuantumTheory.YangMills.WilsonPhysicalConvexity
