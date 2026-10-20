import Mettapedia.QuantumTheory.YangMills.WilsonCovariantEnergy
import Mettapedia.QuantumTheory.YangMills.WilsonLatticeSobolev

/-!
# Critical Sobolev control of actual Wilson curvature

Discrete Kato transports the scalar four-dimensional torus estimate to the
actual SU(2) link connection. Every curvature component, color and ordered
backward-plaquette frame is retained. The twelve cubic contacts in the
covariant Hodge identity are bounded by the same critical curvature norm.

For total curvature energy `M`, full covariant gradient energy `G` and
fine side `L = n + 3`, the cubic bound is
`288 * sqrt M * G + 8 * M * sqrt M / L^2`.
If every plaquette potential is at most one, the quartic energy is bounded
by `72 * M * G + 2 * M^2 / L^2`. Absorption at `M <= 2^(-24)` controls
`G` by four times the two-direction plane derivative energy, with the
harmonic remainder `24 * M * sqrt M / L^2`.

In particular, actual total Wilson action `S <= 2^(-25)` gives
`G <= 4 * Dplane + 72 * S * sqrt S / L^2`. All constants precede volume,
field and gauge choice. This is a small-total-action estimate; no local
small-plaquette theorem or comparison of integrated free energies follows
from it alone. The periodic mass term is essential and is not dropped.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
noncomputable section
open Finset
open scoped Classical Quaternion InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonCovariantEnergy
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedDissipation

lemma energy_nonneg {n : ℕ} (f : Field n) : 0≤energy f := sum_nonneg (fun _ _=>sq_nonneg _)
lemma fourthEnergy_nonneg {n : ℕ} (f : Field n) : 0≤fourthEnergy f := sum_nonneg (fun _ _=>by positivity)

lemma covariant_kato {n : ℕ} (U : Link 4 n → SU2) (f : Field n) (μ : Fin 4) (x : Site 4 n) :
    |WilsonLatticeSobolev.difference (fun y=>‖f y‖) μ x|≤‖plus U μ f x‖ := by
  change |‖f (x+step μ)‖-‖f x‖|≤‖forward U μ f x-f x‖
  rw [←norm_forward U μ f x]
  exact abs_norm_sub_norm_le _ _

lemma norm_gradientEnergy_le {n : ℕ} (U : Link 4 n → SU2) (f : Field n) :
    WilsonLatticeSobolev.gradientEnergy (fun x=>‖f x‖)≤∑μ : Fin 4,energy (plus U μ f) := by
  unfold WilsonLatticeSobolev.gradientEnergy WilsonLatticeSobolev.directionEnergy energy
  apply sum_le_sum
  intro μ _
  apply sum_le_sum
  intro x _
  have h := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (covariant_kato U f μ x)
  simpa only [sq_abs] using h

/-- Critical counting-measure Sobolev bound for an arbitrary covariant field. -/
theorem covariant_sobolev {n : ℕ} (U : Link 4 n → SU2) (f : Field n) :
    Real.sqrt (fourthEnergy f)≤72*(∑μ : Fin 4,energy (plus U μ f))+2*energy f/(n+3:ℝ)^2 := by
  have h := WilsonLatticeSobolev.critical_sobolev (fun x=>‖f x‖) (fun _=>norm_nonneg _)
  change Real.sqrt (fourthEnergy f)≤72*WilsonLatticeSobolev.gradientEnergy (fun x=>‖f x‖)+
    2*energy f/(n+3:ℝ)^2 at h
  have hg := norm_gradientEnergy_le U f
  linarith only [h,hg]

def formEnergy {n : ℕ} (F : Form n) : ℝ := ∑i : Fin 6,energy (F i)

private lemma six_sum (f : Fin 6 → ℝ) : ∑i,f i=f 0+f 1+f 2+f 3+f 4+f 5 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change f 0+(f 1+(f 2+(f 3+(f 4+f 5))))=_
  ring

lemma gradientEnergy_eq_sum {n : ℕ} (U : Link 4 n → SU2) (F : Form n) :
    gradientEnergy U F=∑μ : Fin 4,∑i : Fin 6,energy (plus U μ (F i)) := by
  simp only [gradientEnergy,six_sum]

theorem form_sobolev {n : ℕ} (U : Link 4 n → SU2) (F : Form n) :
    (∑i : Fin 6,Real.sqrt (fourthEnergy (F i)))≤72*gradientEnergy U F+2*formEnergy F/(n+3:ℝ)^2 := by
  have h := sum_le_sum (fun i (_ : i∈(univ : Finset (Fin 6)))=>covariant_sobolev U (F i))
  simp only [sum_add_distrib,←mul_sum,←sum_div] at h
  rw [sum_comm (s:=(univ : Finset (Fin 6))) (t:=(univ : Finset (Fin 4)))] at h
  simpa only [gradientEnergy_eq_sum,formEnergy] using h

lemma sqrt_fourthEnergy_le {n : ℕ} (f : Field n) : Real.sqrt (fourthEnergy f)≤energy f := by
  apply (Real.sqrt_le_left (energy_nonneg f)).mpr
  have h := sum_sq_le_sq_sum_of_nonneg (s:=univ) (f:=fun x : Site 4 n=>‖f x‖^2)
    (fun _ _=>sq_nonneg _)
  simpa only [←pow_mul,energy,fourthEnergy] using h

lemma curvature_formEnergy {n : ℕ} (U : Link 4 n → SU2) :
    formEnergy (curvature U)=WilsonBianchi.curvatureEnergy U := by
  rw [formEnergy,six_sum]
  unfold energy WilsonBianchi.curvatureEnergy
  simp_rw [skew_eq_im,←faceAlong_eq_holonomy]
  rw [Fintype.sum_prod_type,sum_comm,WilsonMaxwellBlock.PathBlock.sum_plane_four]
  rfl

lemma curvatureEnergy_le_action {n : ℕ} (U : Link 4 n → SU2) :
    WilsonBianchi.curvatureEnergy U≤2*SU2WilsonAssembly.ScaleTwo.totalAction n U := by
  exact (WilsonBianchi.curvatureEnergy_comparison U
    (fun p=>(SU2WilsonBlockIntegration.potential_bounds _).2)).2

lemma planeAxes_lt (i : Fin 6) : (planeAxes i).1<(planeAxes i).2 := by
  fin_cases i <;> decide

lemma potential_sq_le_norm_im_fourth (q : SU2) (hq : SU2WilsonBlockIntegration.potential q≤1) :
    SU2WilsonBlockIntegration.potential q^2≤‖(quaternion q).im‖^4 := by
  have he := WilsonBianchi.norm_skew_potential q
  rw [skew_eq_im] at he
  have hh : SU2WilsonBlockIntegration.potential q≤‖(quaternion q).im‖^2 := by
    have h := mul_nonneg (SU2WilsonBlockIntegration.potential_bounds q).1 (sub_nonneg.mpr hq)
    nlinarith only [h,he]
  have hs := (sq_le_sq₀ (SU2WilsonBlockIntegration.potential_bounds q).1 (sq_nonneg _)).mpr hh
  simpa only [←pow_mul] using hs

theorem quarticEnergy_le_fourth_curvature {n : ℕ} (U : Link 4 n → SU2)
    (hU : ∀p : Plaquette 4 n,SU2WilsonBlockIntegration.potential (holonomy (fun i=>U (linkAt p i)))≤1) :
    quarticEnergy U≤∑i : Fin 6,fourthEnergy (curvature U i) := by
  have hp (i : Fin 6) : planeQuartic U (planeAxes i).1 (planeAxes i).2≤fourthEnergy (curvature U i) := by
    unfold planeQuartic fourthEnergy
    apply sum_le_sum
    intro x _
    rw [curvature_eq]
    apply potential_sq_le_norm_im_fourth
    let p : Plaquette 4 n := (x,⟨planeAxes i,planeAxes_lt i⟩)
    have h := hU p
    rw [←faceAlong_eq_holonomy] at h
    exact h
  have h := sum_le_sum (fun i (_ : i∈(univ : Finset (Fin 6)))=>hp i)
  have he : (∑i : Fin 6,planeQuartic U (planeAxes i).1 (planeAxes i).2)=quarticEnergy U := by
    rw [six_sum,quarticEnergy_eq_planes]
    rfl
  rwa [he] at h

lemma quartic_root_le_sum_roots {n : ℕ} (U : Link 4 n → SU2)
    (hU : ∀p : Plaquette 4 n,SU2WilsonBlockIntegration.potential (holonomy (fun i=>U (linkAt p i)))≤1) :
    Real.sqrt (quarticEnergy U)≤∑i : Fin 6,Real.sqrt (fourthEnergy (curvature U i)) := by
  have h := quarticEnergy_le_fourth_curvature U hU
  have hs := sum_sq_le_sq_sum_of_nonneg (s:=univ)
    (f:=fun i : Fin 6=>Real.sqrt (fourthEnergy (curvature U i))) (fun _ _=>Real.sqrt_nonneg _)
  simp_rw [Real.sq_sqrt (fourthEnergy_nonneg _)] at hs
  apply (Real.sqrt_le_left (sum_nonneg (fun _ _=>Real.sqrt_nonneg _))).mpr
  exact h.trans hs

lemma quartic_le_mass_mul_roots {n : ℕ} (U : Link 4 n → SU2)
    (hU : ∀p : Plaquette 4 n,SU2WilsonBlockIntegration.potential (holonomy (fun i=>U (linkAt p i)))≤1) :
    quarticEnergy U≤WilsonBianchi.curvatureEnergy U*
      ∑i : Fin 6,Real.sqrt (fourthEnergy (curvature U i)) := by
  have hp (i : Fin 6) : fourthEnergy (curvature U i)≤WilsonBianchi.curvatureEnergy U*
      Real.sqrt (fourthEnergy (curvature U i)) := by
    have h := sqrt_fourthEnergy_le (curvature U i)
    have hm : energy (curvature U i)≤WilsonBianchi.curvatureEnergy U := by
      rw [←curvature_formEnergy]
      exact single_le_sum (fun _ _=>energy_nonneg _) (mem_univ i)
    have hh := mul_le_mul_of_nonneg_right (h.trans hm) (Real.sqrt_nonneg (fourthEnergy (curvature U i)))
    rw [←pow_two,Real.sq_sqrt (fourthEnergy_nonneg _)] at hh
    exact hh
  have h := (quarticEnergy_le_fourth_curvature U hU).trans
    (sum_le_sum (fun i (_ : i∈(univ : Finset (Fin 6)))=>hp i))
  simpa only [mul_sum] using h

lemma norm_backwardFace_im {n : ℕ} (U : Link 4 n → SU2) (x : Site 4 n) (μ ν : Fin 4) :
    ‖(quaternion (backwardFace U x μ ν)).im‖=‖(quaternion (faceAlong U (x-step ν) μ ν)).im‖ := by
  have he : backwardFace U x μ ν=(U (x-step ν,ν))⁻¹*(faceAlong U (x-step ν) μ ν)⁻¹*
      ((U (x-step ν,ν))⁻¹)⁻¹ := by unfold backwardFace;group
  rw [he,quaternion_conjugate_im,norm_mul,norm_mul,Quaternion.norm_star,norm_quaternion,
    one_mul,mul_one,SU2WilsonAveragedLinearization.quaternion_inv_star,Quaternion.im_star,norm_neg]

lemma planeCurvatureEnergy_le {n : ℕ} (U : Link 4 n → SU2) (μ ν : Fin 4) (hμν : μ<ν) :
    (∑x : Site 4 n,‖(quaternion (faceAlong U x μ ν)).im‖^2)≤WilsonBianchi.curvatureEnergy U := by
  have h (i : Fin 6) : energy (curvature U i)≤WilsonBianchi.curvatureEnergy U := by
    rw [←curvature_formEnergy]
    exact single_le_sum (fun _ _=>energy_nonneg _) (mem_univ i)
  fin_cases μ <;> fin_cases ν <;> norm_num at hμν
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · exact h 5

lemma backwardFaceEnergy_le {n : ℕ} (U : Link 4 n → SU2) (μ ν : Fin 4) (hμν : μ<ν) :
    (∑x : Site 4 n,‖(quaternion (backwardFace U x μ ν)).im‖^2)≤WilsonBianchi.curvatureEnergy U := by
  simp only [norm_backwardFace_im]
  have he : (∑x : Site 4 n,‖(quaternion (faceAlong U (x-step ν) μ ν)).im‖^2)=
      ∑x : Site 4 n,‖(quaternion (faceAlong U x μ ν)).im‖^2 := by
    simpa only [sub_eq_add_neg,Equiv.coe_addRight] using
      Equiv.sum_comp (Equiv.addRight (-step ν)) (fun x : Site 4 n=>‖(quaternion (faceAlong U x μ ν)).im‖^2)
  rw [he]
  exact planeCurvatureEnergy_le U μ ν hμν

lemma abs_inner_comm_le (a b c : ℍ) :
    |inner ℝ b (a*c-c*a)|≤2*‖a‖*‖b‖*‖c‖ := by
  calc
    _≤‖b‖*‖a*c-c*a‖ := abs_real_inner_le_norm _ _
    _≤‖b‖*(‖a*c‖+‖c*a‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    _=_ := by rw [norm_mul,norm_mul];ring

theorem curvatureTriple_le {n : ℕ} (U : Link 4 n → SU2) (μ ν : Fin 4) (hμν : μ<ν) (f g : Field n) :
    |curvatureTriple U μ ν f g|≤Real.sqrt (WilsonBianchi.curvatureEnergy U)*
      (Real.sqrt (fourthEnergy f)+Real.sqrt (fourthEnergy g)) := by
  let a : Site 4 n → ℝ := fun x=>‖(quaternion (backwardFace U x μ ν)).im‖
  let c : Site 4 n → ℝ := fun x=>‖backward U ν (forward U μ g) x‖
  let Z : ℝ := Real.sqrt (∑x : Site 4 n,(‖f x‖*c x)^2)
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Site 4 n))
    (fun x=>‖f x‖^2) (fun x=>(c x)^2)
  norm_num only [←pow_mul] at h2
  change (∑x : Site 4 n,‖f x‖^2*(c x)^2)≤Real.sqrt (fourthEnergy f)*
    Real.sqrt (fourthEnergy (backward U ν (forward U μ g))) at h2
  rw [fourthEnergy_backward,fourthEnergy_forward] at h2
  have hZ : Z^2≤Real.sqrt (fourthEnergy f)*Real.sqrt (fourthEnergy g) := by
    rw [Real.sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))]
    simpa only [mul_pow] using h2
  have hZsum : 2*Z≤Real.sqrt (fourthEnergy f)+Real.sqrt (fourthEnergy g) := by
    apply (sq_le_sq₀ (by positivity) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    nlinarith only [hZ,sq_nonneg (Real.sqrt (fourthEnergy f)-Real.sqrt (fourthEnergy g))]
  have hc := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Site 4 n)) a (fun x=>‖f x‖*c x)
  have ha : Real.sqrt (∑x : Site 4 n,(a x)^2)≤Real.sqrt (WilsonBianchi.curvatureEnergy U) :=
    Real.sqrt_le_sqrt (backwardFaceEnergy_le U μ ν hμν)
  calc
    _≤∑x : Site 4 n,|inner ℝ (f x)
        ((quaternion (backwardFace U x μ ν)).im*(backward U ν (forward U μ g) x)-
          (backward U ν (forward U μ g) x)*(quaternion (backwardFace U x μ ν)).im)| := abs_sum_le_sum_abs _ _
    _≤∑x : Site 4 n,2*a x*‖f x‖*c x :=
      sum_le_sum (fun x _=>abs_inner_comm_le _ _ _)
    _=2*∑x : Site 4 n,a x*(‖f x‖*c x) := by simp only [mul_sum];apply sum_congr rfl;intro x _;ring
    _≤2*(Real.sqrt (∑x : Site 4 n,(a x)^2)*Z) := mul_le_mul_of_nonneg_left hc (by norm_num)
    _≤Real.sqrt (∑x : Site 4 n,(a x)^2)*
        (Real.sqrt (fourthEnergy f)+Real.sqrt (fourthEnergy g)) := by
      have h := mul_le_mul_of_nonneg_left hZsum (Real.sqrt_nonneg (∑x : Site 4 n,(a x)^2))
      nlinarith only [h]
    _≤_ := mul_le_mul_of_nonneg_right ha (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem cubicEnergy_le_roots {n : ℕ} (U : Link 4 n → SU2) :
    |cubicEnergy U (curvature U)|≤4*Real.sqrt (WilsonBianchi.curvatureEnergy U)*
      ∑i : Fin 6,Real.sqrt (fourthEnergy (curvature U i)) := by
  let F := curvature U
  have h0 := abs_le.mp (curvatureTriple_le U 1 2 (by decide) (F 0) (F 1))
  have h1 := abs_le.mp (curvatureTriple_le U 1 3 (by decide) (F 0) (F 2))
  have h2 := abs_le.mp (curvatureTriple_le U 2 3 (by decide) (F 1) (F 2))
  have h3 := abs_le.mp (curvatureTriple_le U 0 2 (by decide) (F 0) (F 3))
  have h4 := abs_le.mp (curvatureTriple_le U 0 3 (by decide) (F 0) (F 4))
  have h5 := abs_le.mp (curvatureTriple_le U 2 3 (by decide) (F 3) (F 4))
  have h6 := abs_le.mp (curvatureTriple_le U 0 1 (by decide) (F 1) (F 3))
  have h7 := abs_le.mp (curvatureTriple_le U 0 3 (by decide) (F 1) (F 5))
  have h8 := abs_le.mp (curvatureTriple_le U 1 3 (by decide) (F 3) (F 5))
  have h9 := abs_le.mp (curvatureTriple_le U 0 1 (by decide) (F 2) (F 4))
  have h10 := abs_le.mp (curvatureTriple_le U 0 2 (by decide) (F 2) (F 5))
  have h11 := abs_le.mp (curvatureTriple_le U 1 2 (by decide) (F 4) (F 5))
  rw [six_sum]
  unfold cubicEnergy
  apply abs_le.mpr
  constructor <;> nlinarith only [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,
    h5.1,h5.2,h6.1,h6.2,h7.1,h7.2,h8.1,h8.2,h9.1,h9.2,h10.1,h10.2,h11.1,h11.2]

lemma gradientEnergy_nonneg {n : ℕ} (U : Link 4 n → SU2) (F : Form n) :
    0≤gradientEnergy U F := by
  rw [gradientEnergy_eq_sum]
  exact sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>energy_nonneg _))

/-- The actual twelve cubic contacts, including their transported frames. -/
theorem cubicEnergy_abs_le_gradient {n : ℕ} (U : Link 4 n → SU2) :
    |cubicEnergy U (curvature U)|≤
      288*Real.sqrt (WilsonBianchi.curvatureEnergy U)*gradientEnergy U (curvature U)+
        8*WilsonBianchi.curvatureEnergy U*Real.sqrt (WilsonBianchi.curvatureEnergy U)/(n+3:ℝ)^2 := by
  have h := cubicEnergy_le_roots U
  have hs := form_sobolev U (curvature U)
  rw [curvature_formEnergy] at hs
  calc
    _≤4*Real.sqrt (WilsonBianchi.curvatureEnergy U)*
      ∑i : Fin 6,Real.sqrt (fourthEnergy (curvature U i)) := h
    _≤4*Real.sqrt (WilsonBianchi.curvatureEnergy U)*
      (72*gradientEnergy U (curvature U)+2*WilsonBianchi.curvatureEnergy U/(n+3:ℝ)^2) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _=_ := by ring

theorem quartic_root_le_gradient {n : ℕ} (U : Link 4 n → SU2)
    (hU : ∀p : Plaquette 4 n,SU2WilsonBlockIntegration.potential (holonomy (fun i=>U (linkAt p i)))≤1) :
    Real.sqrt (quarticEnergy U)≤72*gradientEnergy U (curvature U)+
      2*WilsonBianchi.curvatureEnergy U/(n+3:ℝ)^2 := by
  have hs := form_sobolev U (curvature U)
  rw [curvature_formEnergy] at hs
  exact (quartic_root_le_sum_roots U hU).trans hs

theorem quartic_le_gradient {n : ℕ} (U : Link 4 n → SU2)
    (hU : ∀p : Plaquette 4 n,SU2WilsonBlockIntegration.potential (holonomy (fun i=>U (linkAt p i)))≤1) :
    quarticEnergy U≤72*WilsonBianchi.curvatureEnergy U*gradientEnergy U (curvature U)+
      2*WilsonBianchi.curvatureEnergy U^2/(n+3:ℝ)^2 := by
  have hs := form_sobolev U (curvature U)
  rw [curvature_formEnergy] at hs
  calc
    _≤WilsonBianchi.curvatureEnergy U*∑i : Fin 6,Real.sqrt (fourthEnergy (curvature U i)) :=
      quartic_le_mass_mul_roots U hU
    _≤WilsonBianchi.curvatureEnergy U*(72*gradientEnergy U (curvature U)+
        2*WilsonBianchi.curvatureEnergy U/(n+3:ℝ)^2) :=
      mul_le_mul_of_nonneg_left hs (WilsonBianchi.curvatureEnergy_nonneg U)
    _=_ := by ring

/-- Critical absorption with the finite-size harmonic remainder explicit. -/
theorem small_curvature_gradient {n : ℕ} (U : Link 4 n → SU2)
    (hU : ∀p : Plaquette 4 n,SU2WilsonBlockIntegration.potential (holonomy (fun i=>U (linkAt p i)))≤1)
    (hM : WilsonBianchi.curvatureEnergy U≤1/16777216) :
    gradientEnergy U (curvature U)≤4*covariantCurvatureEnergy U+
      24*WilsonBianchi.curvatureEnergy U*Real.sqrt (WilsonBianchi.curvatureEnergy U)/(n+3:ℝ)^2 := by
  let M := WilsonBianchi.curvatureEnergy U
  let G := gradientEnergy U (curvature U)
  let D := covariantCurvatureEnergy U
  let C := cubicEnergy U (curvature U)
  let Q := quarticEnergy U
  have hnM : 0≤M := WilsonBianchi.curvatureEnergy_nonneg U
  have hnG : 0≤G := gradientEnergy_nonneg U _
  have hroot : Real.sqrt M≤1/4096 := by
    apply (Real.sqrt_le_left (by norm_num : (0:ℝ)≤1/4096)).mpr
    change M≤1/16777216 at hM
    nlinarith only [hM]
  have hcoef : 576*Real.sqrt M+64512*M≤1/4 := by
    change M≤1/16777216 at hM
    nlinarith only [hroot,hM]
  have hquad : M^2≤(1/4096:ℝ)*M*Real.sqrt M := by
    calc
      _=(M*Real.sqrt M)*Real.sqrt M := by
        rw [mul_assoc,←pow_two,Real.sq_sqrt hnM]
        ring
      _≤(M*Real.sqrt M)*(1/4096) :=
        mul_le_mul_of_nonneg_left hroot (mul_nonneg hnM (Real.sqrt_nonneg M))
      _=_ := by ring
  have hmean : 16*M*Real.sqrt M+1792*M^2≤18*M*Real.sqrt M := by
    nlinarith only [hquad,mul_nonneg hnM (Real.sqrt_nonneg M)]
  have he := (wilson_weitzenbock_remainder U).2
  have hf := wilsonForceEnergy_le_covariantCurvature U
  have hc := cubicEnergy_abs_le_gradient U
  have hq := quartic_le_gradient U hU
  have h0 : G≤3*D+2*|C|+896*Q := by
    have ha := neg_abs_le C
    change G+2*C-wilsonForceEnergy U≤896*Q at he
    change wilsonForceEnergy U≤3*D at hf
    linarith only [he,hf,ha]
  have h1 : G≤3*D+(576*Real.sqrt M+64512*M)*G+
      (16*M*Real.sqrt M+1792*M^2)/(n+3:ℝ)^2 := by
    calc
      _≤3*D+2*|C|+896*Q := h0
      _≤3*D+2*(288*Real.sqrt M*G+8*M*Real.sqrt M/(n+3:ℝ)^2)+
          896*(72*M*G+2*M^2/(n+3:ℝ)^2) := by gcongr
      _=_ := by ring
  have h2 : G≤3*D+(1/4:ℝ)*G+18*M*Real.sqrt M/(n+3:ℝ)^2 := by
    refine h1.trans ?_
    gcongr
  change G≤4*D+24*M*Real.sqrt M/(n+3:ℝ)^2
  have h3 : (3/4:ℝ)*G≤3*D+18*M*Real.sqrt M/(n+3:ℝ)^2 := by linarith only [h2]
  calc
    _=(4/3:ℝ)*((3/4:ℝ)*G) := by ring
    _≤(4/3:ℝ)*(3*D+18*M*Real.sqrt M/(n+3:ℝ)^2) :=
      mul_le_mul_of_nonneg_left h3 (by norm_num)
    _=_ := by ring

/-- A total Wilson action radius, chosen before every volume and actual field. -/
theorem small_action_gradient {n : ℕ} (U : Link 4 n → SU2)
    (hS : SU2WilsonAssembly.ScaleTwo.totalAction n U≤1/33554432) :
    gradientEnergy U (curvature U)≤4*covariantCurvatureEnergy U+
      72*SU2WilsonAssembly.ScaleTwo.totalAction n U*
        Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction n U)/(n+3:ℝ)^2 := by
  let S := SU2WilsonAssembly.ScaleTwo.totalAction n U
  let M := WilsonBianchi.curvatureEnergy U
  have hnS : 0≤S := SU2WilsonAssembly.ScaleTwo.totalAction_nonneg n U
  have hnM : 0≤M := WilsonBianchi.curvatureEnergy_nonneg U
  have hMS : M≤2*S := curvatureEnergy_le_action U
  have hU (p : Plaquette 4 n) : SU2WilsonBlockIntegration.potential (holonomy (fun i=>U (linkAt p i)))≤1 := by
    have h := SU2WilsonAssembly.ScaleTwo.plaquette_potential_le_totalAction n U p
    linarith only [h,hS]
  have hM : WilsonBianchi.curvatureEnergy U≤1/16777216 := by
    change M≤1/16777216
    change S≤1/33554432 at hS
    linarith only [hMS,hS]
  have hroot : Real.sqrt M≤(3/2:ℝ)*Real.sqrt S := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg M) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hnM,Real.sq_sqrt hnS]
    nlinarith only [hMS,hnS]
  have hp := mul_le_mul hMS hroot (Real.sqrt_nonneg M) (mul_nonneg (by norm_num) hnS)
  have hh : M*Real.sqrt M≤3*S*Real.sqrt S := by nlinarith only [hp]
  have h := small_curvature_gradient U hU hM
  refine h.trans ?_
  change 4*covariantCurvatureEnergy U+24*M*Real.sqrt M/(n+3:ℝ)^2≤
    4*covariantCurvatureEnergy U+72*S*Real.sqrt S/(n+3:ℝ)^2
  have hnum : 24*M*Real.sqrt M≤72*S*Real.sqrt S := by nlinarith only [hh]
  have hdiv := div_le_div_of_nonneg_right hnum (sq_nonneg (n+3:ℝ))
  linarith only [hdiv]

end Mettapedia.QuantumTheory.YangMills.WilsonCovariantEnergy
