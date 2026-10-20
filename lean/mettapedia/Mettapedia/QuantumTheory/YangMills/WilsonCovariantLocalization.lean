import Mettapedia.QuantumTheory.YangMills.WilsonCovariantTransport
import Mettapedia.QuantumTheory.YangMills.WilsonLatticeWindows

/-!
# Uniformly local critical control of Wilson curvature

Translated scalar windows satisfy an exact finite IMS identity in the
actual SU(2) connection. Their two-axis correlations retain all twelve
ordered Hodge commutators. Critical Holder and Sobolev estimates then use
actual curvature on each window support, in place of small total action.

For every `2 <= R <= L`, if each translated tensor-tent support has
Wilson action at most `delta <= 2^(-40)` in every plane, then

`Gfull <= 4 Dplane + 2^23 sqrt(delta) M / R^2`,

where `M` is the total imaginary-curvature energy. Constants and radius
precede lattice volume and field. Every local action and boundary budget
is explicit. No gauge fixing or continuum estimate is assumed.

The potential moments also obey
`sum Vp^(3/2) <= 72 sqrt(delta) G + 2048 sqrt(delta) M / R^2` and
`Q <= 144 delta G + 4096 delta M / R^2` under the explicit local premise.

This is an actual-field local estimate. Local control along all soft
histories, extensive generated coercivity and relative Haar entropy are
separate obligations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
noncomputable section
open Finset
open scoped Classical Quaternion InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonCovariantEnergy
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonAveragedDissipation
open SU2WilsonBlockIntegration


def windowMass {n : ℕ} (w : Site 4 n → ℝ) : ℝ := ∑x,(w x)^2

def windowCorrelation {n : ℕ} (w : Site 4 n → ℝ) (a : Site 4 n) : ℝ := ∑x,w (x+a)*w x

def windowBoundary {n : ℕ} (w : Site 4 n → ℝ) (a : Site 4 n) : ℝ := ∑x,(w (x+a)-w x)^2

def cutoff {n : ℕ} (w : Site 4 n → ℝ) (c : Site 4 n) (f : Field n) : Field n :=
  fun x=>w (x-c) • f x

lemma sum_window_shift {n : ℕ} (w : Site 4 n → ℝ) (x : Site 4 n) :
    (∑c : Site 4 n,(w (x-c))^2)=windowMass w := by
  exact Equiv.sum_comp (Equiv.subLeft x) (fun y : Site 4 n=>(w y)^2)

lemma sum_window_correlation {n : ℕ} (w : Site 4 n → ℝ) (x a : Site 4 n) :
    (∑c : Site 4 n,w (x+a-c)*w (x-c))=windowCorrelation w a := by
  have h := Equiv.sum_comp (Equiv.subLeft x) (fun y : Site 4 n=>w (y+a)*w y)
  change (∑c : Site 4 n,w ((x-c)+a)*w (x-c))=windowCorrelation w a at h
  simpa only [sub_add_eq_add_sub] using h

lemma windowBoundary_eq {n : ℕ} (w : Site 4 n → ℝ) (a : Site 4 n) :
    windowBoundary w a=2*(windowMass w-windowCorrelation w a) := by
  have hs := Equiv.sum_comp (Equiv.addRight a) (fun x : Site 4 n=>(w x)^2)
  unfold windowBoundary windowMass windowCorrelation
  simp_rw [sub_sq]
  rw [sum_add_distrib,sum_sub_distrib]
  simp_rw [mul_assoc,←mul_sum]
  change (∑x : Site 4 n,(w (x+a))^2)-2*(∑x : Site 4 n,w (x+a)*w x)+(∑x : Site 4 n,(w x)^2)=_
  change (∑x : Site 4 n,(w (x+a))^2)=∑x : Site 4 n,(w x)^2 at hs
  rw [hs]
  ring

lemma windowCorrelation_le {n : ℕ} (w : Site 4 n → ℝ) (a : Site 4 n) :
    windowCorrelation w a≤windowMass w := by
  have h : 0≤windowBoundary w a := sum_nonneg (fun _ _=>sq_nonneg _)
  rw [windowBoundary_eq] at h
  linarith only [h]

lemma forward_cutoff {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (μ : Fin 4) (f : Field n) (x : Site 4 n) :
    forward U μ (cutoff w c f) x=w (x+step μ-c) • forward U μ f x := by
  simp only [forward,cutoff,mul_smul_comm,smul_mul_assoc]

lemma backward_cutoff {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (μ : Fin 4) (f : Field n) (x : Site 4 n) :
    backward U μ (cutoff w c f) x=w (x-step μ-c) • backward U μ f x := by
  simp only [backward,cutoff,mul_smul_comm,smul_mul_assoc]

lemma sum_cutoff_energy {n : ℕ} (w : Site 4 n → ℝ) (f : Field n) :
    (∑c : Site 4 n,energy (cutoff w c f))=windowMass w*energy f := by
  unfold energy
  rw [sum_comm]
  simp only [cutoff,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,←sum_mul,sum_window_shift,←mul_sum]

lemma sum_cutoff_forward_pairing {n : ℕ} (U : Link 4 n → SU2)
    (w : Site 4 n → ℝ) (μ : Fin 4) (f g : Field n) :
    (∑c : Site 4 n,pairing (forward U μ (cutoff w c f)) (cutoff w c g))=
      windowCorrelation w (step μ)*pairing (forward U μ f) g := by
  unfold pairing
  rw [sum_comm]
  simp only [forward_cutoff,cutoff,real_inner_smul_left,real_inner_smul_right]
  have hp (x c : Site 4 n) :
      w (x-c)*(w (x+step μ-c)*inner ℝ (forward U μ f x) (g x))=
        (w (x+step μ-c)*w (x-c))*inner ℝ (forward U μ f x) (g x) := by ring
  simp_rw [hp]
  simp only [←sum_mul,sum_window_correlation,←mul_sum]

/-- Exact finite translated-window IMS identity for the actual SU(2) connection. -/
lemma sum_cutoff_derivative_energy {n : ℕ} (U : Link 4 n → SU2)
    (w : Site 4 n → ℝ) (μ : Fin 4) (f : Field n) :
    (∑c : Site 4 n,energy (plus U μ (cutoff w c f)))=
      windowCorrelation w (step μ)*energy (plus U μ f)+windowBoundary w (step μ)*energy f := by
  simp only [plus,energy_sub,energy_forward,sum_add_distrib,sum_sub_distrib,←mul_sum,
    sum_cutoff_energy,sum_cutoff_forward_pairing,windowBoundary_eq]
  ring


lemma windowCorrelation_nonneg {n : ℕ} {w : Site 4 n → ℝ} (hw : ∀x,0≤w x) (a : Site 4 n) :
    0≤windowCorrelation w a := sum_nonneg (fun _ _=>mul_nonneg (hw _) (hw _))

lemma sum_cutoff_derivative_energy_le {n : ℕ} (U : Link 4 n → SU2)
    (w : Site 4 n → ℝ) (μ : Fin 4) (f : Field n) :
    (∑c : Site 4 n,energy (plus U μ (cutoff w c f)))≤
      windowMass w*energy (plus U μ f)+windowBoundary w (step μ)*energy f := by
  rw [sum_cutoff_derivative_energy]
  have h:=mul_le_mul_of_nonneg_right (windowCorrelation_le w (step μ)) (energy_nonneg (plus U μ f))
  linarith only [h]

def cutoffForm {n : ℕ} (w : Site 4 n → ℝ) (c : Site 4 n) (F : Form n) : Form n :=
  fun i=>cutoff w c (F i)

def windowGradient {n : ℕ} (w : Site 4 n → ℝ) : ℝ := ∑μ : Fin 4,windowBoundary w (step μ)

lemma sum_cutoff_formEnergy {n : ℕ} (w : Site 4 n → ℝ) (F : Form n) :
    (∑c : Site 4 n,formEnergy (cutoffForm w c F))=windowMass w*formEnergy F := by
  simp only [formEnergy,cutoffForm]
  rw [sum_comm]
  simp only [sum_cutoff_energy,←mul_sum]

lemma sum_cutoff_gradientEnergy_le {n : ℕ} (U : Link 4 n → SU2)
    (w : Site 4 n → ℝ) (F : Form n) :
    (∑c : Site 4 n,gradientEnergy U (cutoffForm w c F))≤
      windowMass w*gradientEnergy U F+windowGradient w*formEnergy F := by
  simp only [gradientEnergy_eq_sum,cutoffForm]
  rw [sum_comm]
  have hp (μ : Fin 4) :
      (∑c : Site 4 n,∑i : Fin 6,energy (plus U μ (cutoff w c (F i))))≤
        windowMass w*(∑i : Fin 6,energy (plus U μ (F i)))+windowBoundary w (step μ)*formEnergy F := by
    rw [sum_comm]
    have h:=sum_le_sum (fun i (_ : i∈(univ : Finset (Fin 6)))=>sum_cutoff_derivative_energy_le U w μ (F i))
    simpa only [sum_add_distrib,←mul_sum,formEnergy] using h
  have h:=sum_le_sum (fun μ (_ : μ∈(univ : Finset (Fin 4)))=>hp μ)
  simpa only [sum_add_distrib,←mul_sum,←sum_mul,windowGradient] using h

/-- Critical finite-window Sobolev sum; its boundary error is explicit. -/
lemma localized_sobolev {n : ℕ} (U : Link 4 n → SU2)
    (w : Site 4 n → ℝ) (F : Form n) :
    (∑c : Site 4 n,∑i : Fin 6,Real.sqrt (fourthEnergy (cutoff w c (F i))))≤
      72*(windowMass w*gradientEnergy U F+windowGradient w*formEnergy F)+
        2*windowMass w*formEnergy F/(n+3:ℝ)^2 := by
  have h:=sum_le_sum (fun c (_ : c∈(univ : Finset (Site 4 n)))=>form_sobolev U (cutoffForm w c F))
  simp only [sum_add_distrib,←mul_sum,←sum_div] at h
  rw [sum_cutoff_formEnergy] at h
  have hg:=sum_cutoff_gradientEnergy_le U w F
  change (∑c : Site 4 n,∑i : Fin 6,Real.sqrt (fourthEnergy (cutoff w c (F i))))≤
    72*(∑c : Site 4 n,gradientEnergy U (cutoffForm w c F))+
      2*(windowMass w*formEnergy F)/(n+3:ℝ)^2 at h
  calc
    _≤72*(∑c : Site 4 n,gradientEnergy U (cutoffForm w c F))+
        2*(windowMass w*formEnergy F)/(n+3:ℝ)^2 := h
    _≤72*(windowMass w*gradientEnergy U F+windowGradient w*formEnergy F)+
        2*(windowMass w*formEnergy F)/(n+3:ℝ)^2 := by gcongr
    _=_ := by ring

lemma forward_backward_cutoff {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (μ ν : Fin 4) (g : Field n) (x : Site 4 n) :
    forward U μ (backward U ν (cutoff w c g)) x=
      w (x+(step μ-step ν)-c) • forward U μ (backward U ν g) x := by
  simp only [forward,backward,cutoff,mul_smul_comm,smul_mul_assoc]
  congr 2
  abel

lemma backward_forward_cutoff {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (μ ν : Fin 4) (g : Field n) (x : Site 4 n) :
    backward U ν (forward U μ (cutoff w c g)) x=
      w (x+(step μ-step ν)-c) • backward U ν (forward U μ g) x := by
  simp only [forward,backward,cutoff,mul_smul_comm,smul_mul_assoc]
  congr 2
  abel

lemma sum_cutoff_mixed {n : ℕ} (U : Link 4 n → SU2)
    (w : Site 4 n → ℝ) (μ ν : Fin 4) (f g : Field n) :
    (∑c : Site 4 n,mixed U μ ν (cutoff w c f) (cutoff w c g))=
      windowCorrelation w (step μ-step ν)*mixed U μ ν f g := by
  unfold mixed pairing
  rw [sum_comm]
  simp only [Pi.sub_apply,forward_backward_cutoff,backward_forward_cutoff,cutoff,←smul_sub,
    real_inner_smul_left,real_inner_smul_right]
  simp_rw [←mul_assoc]
  simp only [←sum_mul,sum_window_correlation,←mul_sum]

/-- Actual transported chord mass on one translated window. -/
def localChordEnergy {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (μ ν : Fin 4) : ℝ :=
  ∑x : Site 4 n,if w (x-c)=0 then 0 else ‖quaternion (backwardFace U x μ ν)-1‖^2

lemma localChordEnergy_nonneg {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (μ ν : Fin 4) : 0≤localChordEnergy U w c μ ν :=
  sum_nonneg (fun _ _=>by split_ifs <;> positivity)

/-- The exact unitary transport commutator uses only background curvature
on the first cutoff support; every noncommutative frame is retained. -/
lemma cutoff_mixed_le {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (μ ν : Fin 4) (f g : Field n) :
    |mixed U μ ν (cutoff w c f) (cutoff w c g)|≤
      Real.sqrt (localChordEnergy U w c μ ν)*
        (Real.sqrt (fourthEnergy (cutoff w c f))+Real.sqrt (fourthEnergy (cutoff w c g))) := by
  let f' := cutoff w c f
  let g' := cutoff w c g
  let a : Site 4 n → ℝ := fun x=>if w (x-c)=0 then 0 else ‖quaternion (backwardFace U x μ ν)-1‖
  let b : Site 4 n → ℝ := fun x=>‖backward U ν (forward U μ g') x‖
  let Z : ℝ := Real.sqrt (∑x : Site 4 n,(‖f' x‖*b x)^2)
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Site 4 n))
    (fun x=>‖f' x‖^2) (fun x=>(b x)^2)
  norm_num only [←pow_mul] at h2
  change (∑x : Site 4 n,‖f' x‖^2*(b x)^2)≤Real.sqrt (fourthEnergy f')*
    Real.sqrt (fourthEnergy (backward U ν (forward U μ g'))) at h2
  rw [fourthEnergy_backward,fourthEnergy_forward] at h2
  have hZ : Z^2≤Real.sqrt (fourthEnergy f')*Real.sqrt (fourthEnergy g') := by
    rw [Real.sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))]
    simpa only [mul_pow] using h2
  have hZsum : 2*Z≤Real.sqrt (fourthEnergy f')+Real.sqrt (fourthEnergy g') := by
    apply (sq_le_sq₀ (by positivity) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    nlinarith only [hZ,sq_nonneg (Real.sqrt (fourthEnergy f')-Real.sqrt (fourthEnergy g'))]
  have hc := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Site 4 n)) a (fun x=>‖f' x‖*b x)
  have ha : (∑x : Site 4 n,(a x)^2)=localChordEnergy U w c μ ν := by
    apply sum_congr rfl
    intro x _
    dsimp only [a]
    split_ifs <;> simp
  have hp (x : Site 4 n) :
      |inner ℝ (f' x) (forward U μ (backward U ν g') x-backward U ν (forward U μ g') x)|≤
        2*a x*‖f' x‖*b x := by
    by_cases hx : w (x-c)=0
    · simp [f',cutoff,hx,a]
    · rw [transport_commutator]
      have h:=mul_le_mul_of_nonneg_left
        (norm_adjoint_error_le (backwardFace U x μ ν) (backward U ν (forward U μ g') x)) (norm_nonneg (f' x))
      have hinner:=abs_real_inner_le_norm (f' x)
        (quaternion (backwardFace U x μ ν)*backward U ν (forward U μ g') x*
          star (quaternion (backwardFace U x μ ν))-backward U ν (forward U μ g') x)
      dsimp only [a,b]
      rw [ite_eq_right hx]
      nlinarith only [h,hinner]
  change |mixed U μ ν f' g'|≤_
  unfold mixed pairing
  calc
    _≤∑x : Site 4 n,|inner ℝ (f' x)
        (forward U μ (backward U ν g') x-backward U ν (forward U μ g') x)| := abs_sum_le_sum_abs _ _
    _≤∑x : Site 4 n,2*a x*‖f' x‖*b x := sum_le_sum (fun x _=>hp x)
    _=2*∑x : Site 4 n,a x*(‖f' x‖*b x) := by
      simp only [mul_sum];apply sum_congr rfl;intro x _;ring
    _≤2*(Real.sqrt (∑x : Site 4 n,(a x)^2)*Z) := mul_le_mul_of_nonneg_left hc (by norm_num)
    _≤Real.sqrt (∑x : Site 4 n,(a x)^2)*
        (Real.sqrt (fourthEnergy f')+Real.sqrt (fourthEnergy g')) := by
      have h:=mul_le_mul_of_nonneg_left hZsum (Real.sqrt_nonneg (∑x : Site 4 n,(a x)^2))
      nlinarith only [h]
    _=_ := by rw [ha]


def windowFourthRoots {n : ℕ} (w : Site 4 n → ℝ) (F : Form n) : ℝ :=
  ∑c : Site 4 n,∑i : Fin 6,Real.sqrt (fourthEnergy (cutoff w c (F i)))

lemma mixed_le_window_roots {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    {M : ℝ} (hA : 0≤windowMass w)
    (μ ν : Fin 4) (hcor : windowMass w≤4*windowCorrelation w (step μ-step ν))
    (hlocal : ∀c : Site 4 n,localChordEnergy U w c μ ν≤M) (f g : Field n) :
    |windowMass w*mixed U μ ν f g|≤4*Real.sqrt M*
      ((∑c : Site 4 n,Real.sqrt (fourthEnergy (cutoff w c f)))+
        (∑c : Site 4 n,Real.sqrt (fourthEnergy (cutoff w c g)))) := by
  have hC : 0≤windowCorrelation w (step μ-step ν) := by linarith only [hA,hcor]
  have hc := mul_le_mul_of_nonneg_right hcor (abs_nonneg (mixed U μ ν f g))
  have hsum := abs_sum_le_sum_abs
    (fun c : Site 4 n=>mixed U μ ν (cutoff w c f) (cutoff w c g)) univ
  rw [sum_cutoff_mixed,abs_mul,abs_of_nonneg hC] at hsum
  have hp (c : Site 4 n) :
      |mixed U μ ν (cutoff w c f) (cutoff w c g)|≤Real.sqrt M*
        (Real.sqrt (fourthEnergy (cutoff w c f))+Real.sqrt (fourthEnergy (cutoff w c g))) :=
    (cutoff_mixed_le U w c μ ν f g).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hlocal c)) (by positivity))
  have hs:=sum_le_sum (fun c (_ : c∈(univ : Finset (Site 4 n)))=>hp c)
  simp only [sum_add_distrib,←mul_sum] at hs
  rw [abs_mul,abs_of_nonneg hA]
  nlinarith only [hc,hs,hsum]

/-- A local critical curvature bound controls all twelve exact Hodge contacts. -/
lemma commutatorEnergy_le_window_roots {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    {M : ℝ} (hcor : ∀μ ν : Fin 4,μ<ν → windowMass w≤4*windowCorrelation w (step μ-step ν))
    (hlocal : ∀c : Site 4 n,∀μ ν : Fin 4,μ<ν → localChordEnergy U w c μ ν≤M) (F : Form n) :
    |windowMass w*commutatorEnergy U F|≤16*Real.sqrt M*windowFourthRoots w F := by
  have hA : 0≤windowMass w := sum_nonneg (fun _ _=>sq_nonneg _)
  have hp (μ ν : Fin 4) (hlt : μ<ν) (i j : Fin 6) :=
    abs_le.mp (mixed_le_window_roots U w hA μ ν (hcor μ ν hlt) (fun c=>hlocal c μ ν hlt) (F i) (F j))
  have h0:=hp 1 2 (by decide) 0 1
  have h1:=hp 1 3 (by decide) 0 2
  have h2:=hp 2 3 (by decide) 1 2
  have h3:=hp 0 2 (by decide) 0 3
  have h4:=hp 0 3 (by decide) 0 4
  have h5:=hp 2 3 (by decide) 3 4
  have h6:=hp 0 1 (by decide) 1 3
  have h7:=hp 0 3 (by decide) 1 5
  have h8:=hp 1 3 (by decide) 3 5
  have h9:=hp 0 1 (by decide) 2 4
  have h10:=hp 0 2 (by decide) 2 5
  have h11:=hp 1 2 (by decide) 4 5
  let R : Fin 6 → ℝ := fun i=>∑c : Site 4 n,Real.sqrt (fourthEnergy (cutoff w c (F i)))
  have he : windowFourthRoots w F=
      (∑c : Site 4 n,Real.sqrt (fourthEnergy (cutoff w c (F 0))))+
      (∑c : Site 4 n,Real.sqrt (fourthEnergy (cutoff w c (F 1))))+
      (∑c : Site 4 n,Real.sqrt (fourthEnergy (cutoff w c (F 2))))+
      (∑c : Site 4 n,Real.sqrt (fourthEnergy (cutoff w c (F 3))))+
      (∑c : Site 4 n,Real.sqrt (fourthEnergy (cutoff w c (F 4))))+
      (∑c : Site 4 n,Real.sqrt (fourthEnergy (cutoff w c (F 5)))) := by
    unfold windowFourthRoots
    rw [sum_comm]
    change (∑i : Fin 6,R i)=R 0+R 1+R 2+R 3+R 4+R 5
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change R 0+(R 1+(R 2+(R 3+(R 4+R 5))))=_
    ring
  rw [he]
  unfold commutatorEnergy
  apply abs_le.mpr
  constructor <;> nlinarith only [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,
    h5.1,h5.2,h6.1,h6.2,h7.1,h7.2,h8.1,h8.2,h9.1,h9.2,h10.1,h10.2,h11.1,h11.2]


def localPlaneAction {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (μ ν : Fin 4) : ℝ :=
  ∑x : Site 4 n,if w (x-c)=0 then 0 else SU2WilsonBlockIntegration.potential (faceAlong U x μ ν)

lemma localPlaneAction_nonneg {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (μ ν : Fin 4) : 0≤localPlaneAction U w c μ ν :=
  sum_nonneg (fun _ _=>by split_ifs;exact le_rfl;exact (potential_bounds _).1)

lemma localChordEnergy_eq {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (μ ν : Fin 4) :
    localChordEnergy U w c μ ν=2*localPlaneAction U w (c-step ν) μ ν := by
  unfold localChordEnergy localPlaneAction
  simp only [norm_quaternion_sub_one_sq,potential_backwardFace]
  have hp (x : Site 4 n) :
      (if w (x-c)=0 then 0 else 2*SU2WilsonBlockIntegration.potential (faceAlong U (x-step ν) μ ν))=
        2*(if w (x-c)=0 then 0 else SU2WilsonBlockIntegration.potential (faceAlong U (x-step ν) μ ν)) := by
    split_ifs <;> ring
  simp_rw [hp]
  rw [←mul_sum]
  congr 1
  have hs:=Equiv.sum_comp (Equiv.addRight (step (n:=n) ν))
    (fun x : Site 4 n=>if w (x-c)=0 then 0 else SU2WilsonBlockIntegration.potential (faceAlong U (x-step ν) μ ν))
  change (∑x : Site 4 n,if w (x+step ν-c)=0 then 0 else SU2WilsonBlockIntegration.potential (faceAlong U ((x+step ν)-step ν) μ ν))=_ at hs
  rw [←hs]
  apply sum_congr rfl
  intro x _
  have he : x+step ν-c=x-(c-step ν) := by abel
  simp only [he,add_sub_cancel_right]

def localFieldMass {n : ℕ} (w : Site 4 n → ℝ) (c : Site 4 n) (f : Field n) : ℝ :=
  ∑x : Site 4 n,if w (x-c)=0 then 0 else ‖f x‖^2

lemma localFieldMass_nonneg {n : ℕ} (w : Site 4 n → ℝ) (c : Site 4 n) (f : Field n) :
    0≤localFieldMass w c f := sum_nonneg (fun _ _=>by split_ifs <;> positivity)

lemma weighted_fourth_le {n : ℕ} (w : Site 4 n → ℝ) (c : Site 4 n) (f : Field n) :
    (∑x : Site 4 n,(w (x-c))^2*‖f x‖^4)≤
      localFieldMass w c f*Real.sqrt (fourthEnergy (cutoff w c f)) := by
  let a : Site 4 n → ℝ := fun x=>if w (x-c)=0 then 0 else ‖f x‖^2
  let b : Site 4 n → ℝ := fun x=>‖cutoff w c f x‖^2
  have hn (x : Site 4 n) : 0≤a x := by dsimp only [a];split_ifs <;> positivity
  have ha : Real.sqrt (∑x : Site 4 n,(a x)^2)≤localFieldMass w c f := by
    apply (Real.sqrt_le_left (localFieldMass_nonneg w c f)).mpr
    exact sum_sq_le_sq_sum_of_nonneg (s:=univ) (f:=a) (fun x _=>hn x)
  have hc:=Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Site 4 n)) a b
  have he : (∑x : Site 4 n,a x*b x)=(∑x : Site 4 n,(w (x-c))^2*‖f x‖^4) := by
    apply sum_congr rfl
    intro x _
    dsimp only [a,b,cutoff]
    by_cases hx : w (x-c)=0
    · simp [hx]
    · rw [ite_eq_right hx,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      ring
  rw [he] at hc
  have hb : (∑x : Site 4 n,(b x)^2)=fourthEnergy (cutoff w c f) := by
    simp only [b,fourthEnergy,←pow_mul]
  rw [hb] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _))

lemma local_curvature_mass_le {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (i : Fin 6) :
    localFieldMass w c (curvature U i)≤2*localPlaneAction U w c (planeAxes i).1 (planeAxes i).2 := by
  unfold localFieldMass localPlaneAction
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  by_cases hx : w (x-c)=0
  · simp [hx]
  · rw [ite_eq_right hx,ite_eq_right hx,curvature_eq]
    have h:=WilsonBianchi.norm_skew_potential (faceAlong U x (planeAxes i).1 (planeAxes i).2)
    rw [skew_eq_im] at h
    nlinarith only [h,sq_nonneg (SU2WilsonBlockIntegration.potential (faceAlong U x (planeAxes i).1 (planeAxes i).2))]

lemma sum_window_weighted {n : ℕ} (w f : Site 4 n → ℝ) :
    (∑c : Site 4 n,∑x : Site 4 n,(w (x-c))^2*f x)=windowMass w*∑x : Site 4 n,f x := by
  rw [sum_comm]
  simp only [←sum_mul,sum_window_shift,←mul_sum]

lemma weighted_plane_quartic_le {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (i : Fin 6)
    (hU : ∀p : Plaquette 4 n,SU2WilsonBlockIntegration.potential (holonomy (fun j=>U (linkAt p j)))≤1) :
    (∑x : Site 4 n,(w (x-c))^2*SU2WilsonBlockIntegration.potential (faceAlong U x (planeAxes i).1 (planeAxes i).2)^2)≤
      localFieldMass w c (curvature U i)*Real.sqrt (fourthEnergy (cutoff w c (curvature U i))) := by
  have hp (x : Site 4 n) :
      SU2WilsonBlockIntegration.potential (faceAlong U x (planeAxes i).1 (planeAxes i).2)^2≤‖curvature U i x‖^4 := by
    rw [curvature_eq]
    apply potential_sq_le_norm_im_fourth
    let p : Plaquette 4 n := (x,⟨planeAxes i,planeAxes_lt i⟩)
    have h:=hU p
    rw [←faceAlong_eq_holonomy] at h
    exact h
  exact (sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (hp x) (sq_nonneg _))).trans
    (weighted_fourth_le w c (curvature U i))

lemma quarticEnergy_le_window_roots {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    {δ : ℝ} (hlocal : ∀c : Site 4 n,∀μ ν : Fin 4,μ<ν → localPlaneAction U w c μ ν≤δ)
    (hU : ∀p : Plaquette 4 n,SU2WilsonBlockIntegration.potential (holonomy (fun j=>U (linkAt p j)))≤1) :
    windowMass w*quarticEnergy U≤2*δ*windowFourthRoots w (curvature U) := by
  have hp (i : Fin 6) : windowMass w*planeQuartic U (planeAxes i).1 (planeAxes i).2≤
      2*δ*(∑c : Site 4 n,Real.sqrt (fourthEnergy (cutoff w c (curvature U i)))) := by
    have hb (c : Site 4 n) := (weighted_plane_quartic_le U w c i hU).trans
      (mul_le_mul_of_nonneg_right ((local_curvature_mass_le U w c i).trans
        (mul_le_mul_of_nonneg_left (hlocal c _ _ (planeAxes_lt i)) (by norm_num))) (Real.sqrt_nonneg _))
    have h:=sum_le_sum (fun c (_ : c∈(univ : Finset (Site 4 n)))=>hb c)
    rw [sum_window_weighted] at h
    simpa only [planeQuartic,←mul_sum,mul_assoc] using h
  have h:=sum_le_sum (fun i (_ : i∈(univ : Finset (Fin 6)))=>hp i)
  have he : (∑i : Fin 6,planeQuartic U (planeAxes i).1 (planeAxes i).2)=quarticEnergy U := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    norm_num only [Fin.reduceFinMk,planeAxes,Matrix.cons_val_zero,Matrix.cons_val_succ]
    rw [quarticEnergy_eq_planes]
    ring
  rw [←mul_sum,he] at h
  rw [windowFourthRoots,sum_comm]
  simpa only [←mul_sum] using h


lemma windowMass_nonneg {n : ℕ} (w : Site 4 n → ℝ) : 0≤windowMass w :=
  sum_nonneg (fun _ _=>sq_nonneg _)

lemma windowGradient_nonneg {n : ℕ} (w : Site 4 n → ℝ) : 0≤windowGradient w :=
  sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>sq_nonneg _))

/-- Uniformly local critical control, with the exact window boundary budget.
The local action radius and constants precede volume, field and window. -/
theorem local_gradient_weighted {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    {δ : ℝ} (hδ : 0≤δ) (hδsmall : δ≤1/(2:ℝ)^40)
    (hcor : ∀μ ν : Fin 4,μ<ν → windowMass w≤4*windowCorrelation w (step μ-step ν))
    (hlocal : ∀c : Site 4 n,∀μ ν : Fin 4,μ<ν → localPlaneAction U w c μ ν≤δ)
    (hU : ∀p : Plaquette 4 n,SU2WilsonBlockIntegration.potential (holonomy (fun j=>U (linkAt p j)))≤1) :
    windowMass w*gradientEnergy U (curvature U)≤
      4*windowMass w*covariantCurvatureEnergy U+
        262144*Real.sqrt δ*(windowGradient w+windowMass w/(n+3:ℝ)^2)*WilsonBianchi.curvatureEnergy U := by
  let A:=windowMass w
  let B:=windowGradient w
  let M:=WilsonBianchi.curvatureEnergy U
  let G:=gradientEnergy U (curvature U)
  let D:=covariantCurvatureEnergy U
  let Q:=quarticEnergy U
  let Z:=windowFourthRoots w (curvature U)
  let L : ℝ := n+3
  let t : ℝ := 1728*δ+32*Real.sqrt (2*δ)
  let E : ℝ := (72*B+2*A/L^2)*M
  let R : ℝ := Real.sqrt δ*(B+A/L^2)*M
  have hA : 0≤A := windowMass_nonneg w
  have hB : 0≤B := windowGradient_nonneg w
  have hM : 0≤M := WilsonBianchi.curvatureEnergy_nonneg U
  have hG : 0≤G := gradientEnergy_nonneg U _
  have hD : 0≤D := sum_nonneg (fun _ _=>add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hQ : 0≤Q := sum_nonneg (fun _ _=>sq_nonneg _)
  have hZ : 0≤Z := sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>Real.sqrt_nonneg _))
  have ht : 0≤t := by dsimp only [t];positivity
  have hE : 0≤E := by dsimp only [E];positivity
  have hR : 0≤R := by dsimp only [R];positivity
  have hlocalC (c : Site 4 n) (μ ν : Fin 4) (hlt : μ<ν) : localChordEnergy U w c μ ν≤2*δ := by
    rw [localChordEnergy_eq]
    exact mul_le_mul_of_nonneg_left (hlocal _ μ ν hlt) (by norm_num)
  have hc:=commutatorEnergy_le_window_roots U w hcor hlocalC (curvature U)
  have hq:=quarticEnergy_le_window_roots U w hlocal hU
  have hz:=localized_sobolev U w (curvature U)
  rw [curvature_formEnergy] at hz
  change Z≤72*(A*G+B*M)+2*A*M/L^2 at hz
  have hzi : Z≤72*(A*G)+E := by
    calc
      _≤72*(A*G+B*M)+2*A*M/L^2 := hz
      _=_ := by dsimp only [E];ring
  have hh:=wilson_hodge_identity U
  have hb:=bianchiEnergy_le_quartic U
  have hf:=wilsonForceEnergy_le_covariantCurvature U
  have hcomm : -(A*commutatorEnergy U (curvature U))≤16*Real.sqrt (2*δ)*Z :=
    (neg_le_abs _).trans hc
  have hhA:=congrArg (fun r : ℝ=>A*r) hh
  have hbA:=mul_le_mul_of_nonneg_left hb hA
  have hfA:=mul_le_mul_of_nonneg_left hf hA
  have hmain : A*G≤3*A*D+t*Z := by
    dsimp only [t,G,D,Q,A,Z] at *
    nlinarith only [hhA,hbA,hfA,hcomm,hq]
  have hrδ : Real.sqrt δ≤1/1048576 := by
    apply (Real.sqrt_le_left (by norm_num : (0:ℝ)≤1/1048576)).mpr
    norm_num at hδsmall ⊢
    exact hδsmall
  have hdroot : δ≤Real.sqrt δ := by
    have he:=Real.sq_sqrt hδ
    nlinarith only [he,hrδ,Real.sqrt_nonneg δ]
  have h2root : Real.sqrt (2*δ)≤2*Real.sqrt δ := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [mul_pow,Real.sq_sqrt hδ]
    nlinarith only [hδ]
  have htrate : t≤1792*Real.sqrt δ := by dsimp only [t];linarith only [hdroot,h2root]
  have htcoef : 72*t≤1/4 := by nlinarith only [htrate,hrδ]
  have hAG : 0≤A*G := mul_nonneg hA hG
  have htz:=mul_le_mul_of_nonneg_left hzi ht
  have hta:=mul_le_mul_of_nonneg_right htcoef hAG
  have hE72 : E≤72*(B+A/L^2)*M := by
    dsimp only [E]
    have hn : 0≤A/L^2*M := by positivity
    have he : 72*(B+A/L^2)*M-(72*B+2*A/L^2)*M=70*(A/L^2*M) := by ring
    linarith only [hn,he]
  have htE:=mul_le_mul_of_nonneg_right htrate hE
  have hEroot:=mul_le_mul_of_nonneg_left hE72 (mul_nonneg (by norm_num : (0:ℝ)≤1792) (Real.sqrt_nonneg δ))
  have hpay : t*E≤129024*R := by dsimp only [R];nlinarith only [htE,hEroot]
  calc
    _≤4*A*D+262144*R := by nlinarith only [hmain,htz,hta,hpay,hR]
    _=_ := by dsimp only [A,B,D,M,L,R];ring


lemma tent_window_gradient {n R : ℕ} :
    windowGradient (WilsonLatticeWindows.window n R)=
      4*WilsonLatticeWindows.tentBoundary n R*WilsonLatticeWindows.tentMass n R^3 := by
  have hp (μ : Fin 4) : windowBoundary (WilsonLatticeWindows.window n R) (step μ)=
      WilsonLatticeWindows.tentBoundary n R*WilsonLatticeWindows.tentMass n R^3 := by
    rw [windowBoundary_eq]
    change 2*((∑x : Site 4 n,(WilsonLatticeWindows.window n R x)^2)-
      (∑x : Site 4 n,WilsonLatticeWindows.window n R (x+step μ)*WilsonLatticeWindows.window n R x))=_
    rw [WilsonLatticeWindows.window_mass,WilsonLatticeWindows.window_unit_correlation,
      WilsonLatticeWindows.tentBoundary_eq]
    ring
  simp only [windowGradient,hp,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

lemma tent_window_gradient_rate {n R : ℕ} (hR : R≤n+3) (hRpos : 0<R) :
    windowGradient (WilsonLatticeWindows.window n R)*(R : ℝ)^2≤
      16*windowMass (WilsonLatticeWindows.window n R) := by
  rw [tent_window_gradient]
  change 4*WilsonLatticeWindows.tentBoundary n R*WilsonLatticeWindows.tentMass n R^3*(R : ℝ)^2≤
    16*(∑x : Site 4 n,(WilsonLatticeWindows.window n R x)^2)
  rw [WilsonLatticeWindows.window_mass]
  have h:=mul_le_mul_of_nonneg_right (WilsonLatticeWindows.tentBoundary_rate hR hRpos)
    (pow_nonneg (WilsonLatticeWindows.tentMass_nonneg n R) 3)
  nlinarith only [h]

lemma potential_le_localPlaneAction {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (hw : w 0≠0) (x : Site 4 n) (μ ν : Fin 4) :
    SU2WilsonBlockIntegration.potential (faceAlong U x μ ν)≤localPlaneAction U w x μ ν := by
  have h:=single_le_sum (s:=univ) (f:=fun y : Site 4 n=>
    if w (y-x)=0 then 0 else SU2WilsonBlockIntegration.potential (faceAlong U y μ ν))
    (fun _ _=>by split_ifs;exact le_rfl;exact (SU2WilsonBlockIntegration.potential_bounds _).1) (mem_univ x)
  change SU2WilsonBlockIntegration.potential (faceAlong U x μ ν)≤
    ∑y : Site 4 n,if w (y-x)=0 then 0 else SU2WilsonBlockIntegration.potential (faceAlong U y μ ν)
  simpa only [sub_self,ite_eq_right hw] using h

/-- The geometric boundary term is R^-2, uniformly before lattice volume.
Local action means the actual Wilson action on every translated tent support. -/
theorem local_gradient_tent {n R : ℕ} (hR : R≤n+3) (hRtwo : 2≤R)
    (U : Link 4 n → SU2) {δ : ℝ} (hδ : 0≤δ) (hδsmall : δ≤1/(2:ℝ)^40)
    (hlocal : ∀c : Site 4 n,∀μ ν : Fin 4,μ<ν →
      localPlaneAction U (WilsonLatticeWindows.window n R) c μ ν≤δ) :
    gradientEnergy U (curvature U)≤4*covariantCurvatureEnergy U+
      8388608*Real.sqrt δ*WilsonBianchi.curvatureEnergy U/(R : ℝ)^2 := by
  let w:=WilsonLatticeWindows.window n R
  let A:=windowMass w
  let B:=windowGradient w
  let M:=WilsonBianchi.curvatureEnergy U
  let G:=gradientEnergy U (curvature U)
  let D:=covariantCurvatureEnergy U
  let r : ℝ := R
  let L : ℝ := n+3
  have hRpos : 0<R := by omega
  have hr : 0<r := Nat.cast_pos.mpr hRpos
  have hL : 0<L := by dsimp only [L];positivity
  have hA : 0<A := WilsonLatticeWindows.window_mass_pos hR hRpos
  have hB : 0≤B := windowGradient_nonneg w
  have hM : 0≤M := WilsonBianchi.curvatureEnergy_nonneg U
  have hcor (μ ν : Fin 4) (hlt : μ<ν) : windowMass w≤4*windowCorrelation w (step μ-step ν) :=
    WilsonLatticeWindows.window_pair_correlation_lower hR hRtwo μ ν hlt
  have hw : w 0≠0 := by
    dsimp only [w]
    rw [WilsonLatticeWindows.window_zero]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hRpos))
  have hU (p : Plaquette 4 n) :
      SU2WilsonBlockIntegration.potential (holonomy (fun j=>U (linkAt p j)))≤1 := by
    rcases p with ⟨x,⟨⟨μ,ν⟩,hlt⟩⟩
    have h:=(potential_le_localPlaneAction U w hw x μ ν).trans (hlocal x μ ν hlt)
    have hδone : δ≤1 := hδsmall.trans (by norm_num)
    have hh:=h.trans hδone
    rw [←faceAlong_eq_holonomy]
    exact hh
  have h:=local_gradient_weighted U w hδ hδsmall hcor hlocal hU
  change A*G≤4*A*D+262144*Real.sqrt δ*(B+A/L^2)*M at h
  have hb:=tent_window_gradient_rate hR hRpos
  change B*r^2≤16*A at hb
  have hBr : B≤16*A/r^2 := (le_div_iff₀ (sq_pos_of_pos hr)).mpr hb
  have hrL : r≤L := by dsimp only [r,L];exact_mod_cast hR
  have hscale : A/L^2≤A/r^2 := by
    apply div_le_div_of_nonneg_left hA.le (sq_pos_of_pos hr)
    nlinarith only [hrL,hr,hL]
  have hBR : B+A/L^2≤17*A/r^2 := by
    calc
      _≤16*A/r^2+A/r^2 := add_le_add hBr hscale
      _=_ := by ring
  have hcoef:=mul_le_mul_of_nonneg_left hBR (mul_nonneg (by norm_num : (0:ℝ)≤262144) (Real.sqrt_nonneg δ))
  have hcoefM:=mul_le_mul_of_nonneg_right hcoef hM
  have hbudget : A*G≤A*(4*D+4456448*Real.sqrt δ*M/r^2) := by
    calc
      _≤4*A*D+262144*Real.sqrt δ*(B+A/L^2)*M := h
      _≤4*A*D+262144*Real.sqrt δ*(17*A/r^2)*M := add_le_add le_rfl hcoefM
      _=_ := by ring
  have hg:=le_of_mul_le_mul_left hbudget hA
  change G≤4*D+8388608*Real.sqrt δ*M/r^2
  have hn : 0≤Real.sqrt δ*M/r^2 := by positivity
  calc
    _≤4*D+4456448*(Real.sqrt δ*M/r^2) := by simpa only [mul_div_assoc,mul_assoc] using hg
    _≤4*D+8388608*(Real.sqrt δ*M/r^2) := by
      have hh:=mul_le_mul_of_nonneg_right (show (4456448:ℝ)≤8388608 from by norm_num) hn
      linarith only [hh]
    _=_ := by ring

def potentialCubic (v : ℝ) : ℝ := v*Real.sqrt v

lemma potentialCubic_nonneg {v : ℝ} (hv : 0≤v) : 0≤potentialCubic v :=
  mul_nonneg hv (Real.sqrt_nonneg _)

lemma potentialCubic_mono {a b : ℝ} (ha : 0≤a) (hab : a≤b) : potentialCubic a≤potentialCubic b :=
  mul_le_mul hab (Real.sqrt_le_sqrt hab) (Real.sqrt_nonneg _) (ha.trans hab)

lemma sqrt_young {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    3*a*Real.sqrt b≤2*potentialCubic a+potentialCubic b := by
  let x:=Real.sqrt a
  let y:=Real.sqrt b
  have hx : x^2=a := Real.sq_sqrt ha
  have hy : y^2=b := Real.sq_sqrt hb
  have hn : 0≤(x-y)^2*(2*x+y) := mul_nonneg (sq_nonneg _) (by dsimp only [x,y];positivity)
  have he : 2*potentialCubic a+potentialCubic b-3*a*Real.sqrt b=(x-y)^2*(2*x+y) := by
    change 2*(a*x)+b*y-3*a*y=_
    rw [←hx,←hy]
    ring
  linarith only [hn,he]

lemma sqrt_cross_le {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    Real.sqrt a*b≤potentialCubic a+potentialCubic b := by
  have h:=sqrt_young hb ha
  have hna:=potentialCubic_nonneg ha
  have hnb:=potentialCubic_nonneg hb
  nlinarith only [h,hna,hnb]

lemma sqrt_sum_le {ι : Type*} (s : Finset ι) (v : ι → ℝ) (hv : ∀i∈s,0≤v i) :
    Real.sqrt (∑i∈s,v i)≤∑i∈s,Real.sqrt (v i) := by
  apply (Real.sqrt_le_left (sum_nonneg (fun _ _=>Real.sqrt_nonneg _))).mpr
  have h:=sum_sq_le_sq_sum_of_nonneg (s:=s) (f:=fun i=>Real.sqrt (v i)) (fun _ _=>Real.sqrt_nonneg _)
  have he : (∑i∈s,Real.sqrt (v i)^2)=∑i∈s,v i :=
    sum_congr rfl (fun i hi=>Real.sq_sqrt (hv i hi))
  rwa [he] at h

/-- A finite-stencil L^(3/2) estimate with an elementary cardinality constant. -/
lemma potentialCubic_sum_le {ι : Type*} (s : Finset ι) (v : ι → ℝ) (hv : ∀i∈s,0≤v i) :
    potentialCubic (∑i∈s,v i)≤(s.card : ℝ)*∑i∈s,potentialCubic (v i) := by
  have hn:=sum_nonneg hv
  have hroot:=mul_le_mul_of_nonneg_left (sqrt_sum_le s v hv) hn
  have hs:=sum_le_sum (fun i hi=>sum_le_sum (fun j hj=>sqrt_young (hv i hi) (hv j hj)))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,←sum_mul] at hs
  change (∑i∈s,v i)*Real.sqrt (∑i∈s,v i)≤_
  nlinarith only [hroot,hs]

lemma potentialCubic_add_le {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    potentialCubic (a+b)≤2*(potentialCubic a+potentialCubic b) := by
  have h:=potentialCubic_sum_le (univ : Finset (Fin 2)) ![a,b]
    (by intro i _;fin_cases i;exact ha;exact hb)
  simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,card_univ,
    Fintype.card_fin,Nat.cast_ofNat] using h

lemma potentialCubic_two_le {a : ℝ} (ha : 0≤a) : potentialCubic (2*a)≤4*potentialCubic a := by
  have hs : Real.sqrt 2≤2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  unfold potentialCubic
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  have h:=mul_le_mul_of_nonneg_right hs (mul_nonneg ha (Real.sqrt_nonneg a))
  nlinarith only [h]

lemma potentialCubic_sixtyFour {a : ℝ} (_ha : 0≤a) :
    potentialCubic (64*a)=512*potentialCubic a := by
  unfold potentialCubic
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤64)]
  norm_num
  ring

lemma potentialCubic_weighted_sum_le {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (hv : ∀i∈s,0≤v i) {q : ℝ} (hq : 0≤q) (hq1 : q≤1) :
    potentialCubic (q*∑i∈s,v i)≤(s.card : ℝ)*∑i∈s,potentialCubic (v i) := by
  have hn:=sum_nonneg hv
  have hb : q*(∑i∈s,v i)≤∑i∈s,v i := by nlinarith only [mul_le_mul_of_nonneg_right hq1 hn]
  exact (potentialCubic_mono (mul_nonneg hq hn) hb).trans (potentialCubic_sum_le s v hv)


def cubicPotentialEnergy {n : ℕ} (U : Link 4 n → SU2) : ℝ :=
  ∑p : Plaquette 4 n,potentialCubic (potential (holonomy (fun i=>U (linkAt p i))))

lemma cubicPotentialEnergy_nonneg {n : ℕ} (U : Link 4 n → SU2) : 0≤cubicPotentialEnergy U :=
  sum_nonneg (fun _ _=>potentialCubic_nonneg (potential_bounds _).1)


open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonAveragedDissipation

lemma weighted_plane_cubic_local_le {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (i : Fin 6)
    (hU : ∀x : Site 4 n,w (x-c)≠0 → potential (faceAlong U x (planeAxes i).1 (planeAxes i).2)≤1) :
    (∑x : Site 4 n,(w (x-c))^2*potentialCubic (potential (faceAlong U x (planeAxes i).1 (planeAxes i).2)))≤
      Real.sqrt (localPlaneAction U w c (planeAxes i).1 (planeAxes i).2)*
        Real.sqrt (fourthEnergy (cutoff w c (curvature U i))) := by
  let v : Site 4 n → ℝ := fun x=>potential (faceAlong U x (planeAxes i).1 (planeAxes i).2)
  let a : Site 4 n → ℝ := fun x=>if w (x-c)=0 then 0 else Real.sqrt (v x)
  let b : Site 4 n → ℝ := fun x=>(w (x-c))^2*v x
  have hv (x : Site 4 n) : 0≤v x := (potential_bounds _).1
  have h1 : (∑x : Site 4 n,a x*b x)=(∑x : Site 4 n,(w (x-c))^2*potentialCubic (v x)) := by
    apply sum_congr rfl
    intro x _
    dsimp only [a,b,potentialCubic]
    split_ifs with hx
    · simp [hx]
    · ring
  have ha : (∑x : Site 4 n,(a x)^2)=localPlaneAction U w c (planeAxes i).1 (planeAxes i).2 := by
    apply sum_congr rfl
    intro x _
    dsimp only [a]
    split_ifs <;> simp [Real.sq_sqrt (hv x),v]
  have hb : (∑x : Site 4 n,(b x)^2)≤fourthEnergy (cutoff w c (curvature U i)) := by
    apply sum_le_sum
    intro x _
    by_cases hx : w (x-c)=0
    · simp [b,cutoff,hx]
    have hp : (v x)^2≤‖curvature U i x‖^4 := by
      rw [curvature_eq]
      exact potential_sq_le_norm_im_fourth _ (hU x hx)
    have h:=mul_le_mul_of_nonneg_left hp (by positivity : 0≤(w (x-c))^4)
    simpa only [b,cutoff,norm_smul,Real.norm_eq_abs,mul_pow,←pow_mul,show (2:ℕ)*2=4 from by decide,Even.pow_abs (by decide : Even 4)] using h
  have hc:=Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Site 4 n)) a b
  rw [h1,ha] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _))

lemma weighted_plane_cubic_le {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (c : Site 4 n) (i : Fin 6)
    (hU : ∀p : Plaquette 4 n,potential (holonomy (fun j=>U (linkAt p j)))≤1) :
    (∑x : Site 4 n,(w (x-c))^2*potentialCubic (potential (faceAlong U x (planeAxes i).1 (planeAxes i).2)))≤
      Real.sqrt (localPlaneAction U w c (planeAxes i).1 (planeAxes i).2)*
        Real.sqrt (fourthEnergy (cutoff w c (curvature U i))) := by
  apply weighted_plane_cubic_local_le U w c i
  intro x _
  let p : Plaquette 4 n := (x,⟨planeAxes i,planeAxes_lt i⟩)
  have h:=hU p
  rw [←faceAlong_eq_holonomy] at h
  exact h

lemma cubicPotentialEnergy_le_window_roots {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    {δ : ℝ} (hlocal : ∀c : Site 4 n,∀μ ν : Fin 4,μ<ν → localPlaneAction U w c μ ν≤δ)
    (hU : ∀p : Plaquette 4 n,potential (holonomy (fun j=>U (linkAt p j)))≤1) :
    windowMass w*cubicPotentialEnergy U≤Real.sqrt δ*windowFourthRoots w (curvature U) := by
  have hp (i : Fin 6) :
      windowMass w*(∑x : Site 4 n,potentialCubic (potential (faceAlong U x (planeAxes i).1 (planeAxes i).2)))≤
        Real.sqrt δ*(∑c : Site 4 n,Real.sqrt (fourthEnergy (cutoff w c (curvature U i)))) := by
    have hb (c : Site 4 n) := (weighted_plane_cubic_le U w c i hU).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hlocal c _ _ (planeAxes_lt i))) (Real.sqrt_nonneg _))
    have h:=sum_le_sum (fun c (_ : c∈(univ : Finset (Site 4 n)))=>hb c)
    rw [sum_window_weighted] at h
    simpa only [←mul_sum] using h
  have h:=sum_le_sum (fun i (_ : i∈(univ : Finset (Fin 6)))=>hp i)
  have he : (∑i : Fin 6,∑x : Site 4 n,potentialCubic (potential (faceAlong U x (planeAxes i).1 (planeAxes i).2)))=
      cubicPotentialEnergy U := by
    unfold cubicPotentialEnergy
    rw [Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro x _
    rw [WilsonMaxwellBlock.PathBlock.sum_plane_four]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    norm_num only [planeAxes,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.reduceFinMk]
    rw [faceAlong_eq_holonomy U (x,⟨(0,1),by decide⟩),
      faceAlong_eq_holonomy U (x,⟨(0,2),by decide⟩),
      faceAlong_eq_holonomy U (x,⟨(0,3),by decide⟩),
      faceAlong_eq_holonomy U (x,⟨(1,2),by decide⟩),
      faceAlong_eq_holonomy U (x,⟨(1,3),by decide⟩),
      faceAlong_eq_holonomy U (x,⟨(2,3),by decide⟩)]
    ring
  rw [←mul_sum,he] at h
  rw [windowFourthRoots,sum_comm]
  simpa only [←mul_sum] using h

lemma potential_le_of_tent_local {n R : ℕ} (hRpos : 0<R) (U : Link 4 n → SU2) {δ : ℝ}
    (hlocal : ∀c : Site 4 n,∀μ ν : Fin 4,μ<ν →
      localPlaneAction U (WilsonLatticeWindows.window n R) c μ ν≤δ) :
    ∀p : Plaquette 4 n,potential (holonomy (fun j=>U (linkAt p j)))≤δ := by
  have hw : WilsonLatticeWindows.window n R 0≠0 := by
    rw [WilsonLatticeWindows.window_zero]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hRpos))
  intro p
  rcases p with ⟨x,⟨⟨μ,ν⟩,hlt⟩⟩
  have h:=(potential_le_localPlaneAction U _ hw x μ ν).trans (hlocal x μ ν hlt)
  rw [←faceAlong_eq_holonomy]
  exact h

lemma tent_window_roots_le {n R : ℕ} (hR : R≤n+3) (hRpos : 0<R) (U : Link 4 n → SU2) :
    windowFourthRoots (WilsonLatticeWindows.window n R) (curvature U)≤
      windowMass (WilsonLatticeWindows.window n R)*
        (72*gradientEnergy U (curvature U)+2048*WilsonBianchi.curvatureEnergy U/(R : ℝ)^2) := by
  let w:=WilsonLatticeWindows.window n R
  let A:=windowMass w
  let B:=windowGradient w
  let M:=WilsonBianchi.curvatureEnergy U
  let G:=gradientEnergy U (curvature U)
  let r : ℝ := R
  let L : ℝ := n+3
  have hA : 0≤A := windowMass_nonneg w
  have hM : 0≤M := WilsonBianchi.curvatureEnergy_nonneg U
  have hr : 0<r := Nat.cast_pos.mpr hRpos
  have hL : 0<L := by dsimp only [L];positivity
  have h:=localized_sobolev U w (curvature U)
  rw [curvature_formEnergy] at h
  change windowFourthRoots w (curvature U)≤72*(A*G+B*M)+2*A*M/L^2 at h
  have hb:=tent_window_gradient_rate hR hRpos
  change B*r^2≤16*A at hb
  have hBr : B≤16*A/r^2 := (le_div_iff₀ (sq_pos_of_pos hr)).mpr hb
  have hrL : r≤L := by dsimp only [r,L];exact_mod_cast hR
  have hscale : A/L^2≤A/r^2 := by
    apply div_le_div_of_nonneg_left hA (sq_pos_of_pos hr)
    nlinarith only [hrL,hr,hL]
  have hBm:=mul_le_mul_of_nonneg_right hBr hM
  have hAm:=mul_le_mul_of_nonneg_right hscale hM
  have hn : 0≤A*M/r^2 := by positivity
  calc
    _≤72*(A*G+B*M)+2*A*M/L^2 := h
    _≤A*(72*G+2048*M/r^2) := by
      have he : 72*(A*G+B*M)+2*A*M/L^2=72*A*G+72*(B*M)+2*(A/L^2*M) := by ring
      rw [he]
      calc
        _≤72*A*G+72*(16*A/r^2*M)+2*(A/r^2*M) := by linarith only [hBm,hAm]
        _≤A*(72*G+2048*M/r^2) := by
          have heq : A*(72*G+2048*M/r^2)-(72*A*G+72*(16*A/r^2*M)+2*(A/r^2*M))=894*(A*M/r^2) := by ring
          linarith only [hn,heq]

lemma local_cubic_quartic_tent {n R : ℕ} (hR : R≤n+3) (hRtwo : 2≤R)
    (U : Link 4 n → SU2) {δ : ℝ} (hδ : 0≤δ) (hδone : δ≤1)
    (hlocal : ∀c : Site 4 n,∀μ ν : Fin 4,μ<ν →
      localPlaneAction U (WilsonLatticeWindows.window n R) c μ ν≤δ) :
    cubicPotentialEnergy U≤72*Real.sqrt δ*gradientEnergy U (curvature U)+
      2048*Real.sqrt δ*WilsonBianchi.curvatureEnergy U/(R : ℝ)^2 ∧
    quarticEnergy U≤144*δ*gradientEnergy U (curvature U)+
      4096*δ*WilsonBianchi.curvatureEnergy U/(R : ℝ)^2 := by
  let w:=WilsonLatticeWindows.window n R
  have hRpos : 0<R := by omega
  have hA : 0<windowMass w := WilsonLatticeWindows.window_mass_pos hR hRpos
  have hU (p : Plaquette 4 n) : potential (holonomy (fun j=>U (linkAt p j)))≤1 :=
    (potential_le_of_tent_local hRpos U hlocal p).trans hδone
  have hroots:=tent_window_roots_le hR hRpos U
  have hc:=cubicPotentialEnergy_le_window_roots U w hlocal hU
  have hq:=quarticEnergy_le_window_roots U w hlocal hU
  have hc' := hc.trans (mul_le_mul_of_nonneg_left hroots (Real.sqrt_nonneg δ))
  have hq' := hq.trans (mul_le_mul_of_nonneg_left hroots (mul_nonneg (by norm_num) hδ))
  constructor
  · apply le_of_mul_le_mul_left (a:=windowMass w) ?_ hA
    convert hc' using 1 <;> ring
  · apply le_of_mul_le_mul_left (a:=windowMass w) ?_ hA
    convert hq' using 1 <;> ring

end Mettapedia.QuantumTheory.YangMills.WilsonCovariantEnergy
